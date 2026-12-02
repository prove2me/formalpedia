-- Prove2me | Definitions.hex_16.hex_f6.Def_OAIQ553HIB000
-- name    : OAIQ553HIB000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T20:46:14.822184+00:00
-- url     : https://prove2.me/theorems/16f6611b-4309-56da-8be0-8406dbf2f013
-- title:
--   Definitions bundle OAIQ553HIB000 of the split of OpenAI, Superpolynomial graph diameter of simple polytopes
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Geometry.Hirsch.main`, `OAI.Geometry.Hirsch.theorem_1_1`, `OAI.Geometry.Hirsch.superpolynomial_graph_diameter`, `OAI.Geometry.Hirsch.graph_diameter_beats_polynomials`, `OAI.Geometry.Hirsch.not_polynomialHirsch` and `OAI.Geometry.Hirsch.theorem_1_2`, carved from OpenAI's openai/math development (OpenAI, *Superpolynomial graph diameter of simple polytopes*, OpenAI Math Release, November 24, 2026, result family 380, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1551 declarations of OpenAI's Lean: 699 definitions, 95 inductive types or structures, 26 instances and 731 theorems. The definitions and types are `OAI.Geometry.Hirsch.Assembly`, `OAI.Geometry.Hirsch.Assembly.copy`, `OAI.Geometry.Hirsch.Assembly.cp`, `OAI.Geometry.Hirsch.Assembly.driver`, `OAI.Geometry.Hirsch.Assembly.keep`, `OAI.Geometry.Hirsch.Assembly.machine`, `OAI.Geometry.Hirsch.Assembly.package`, `OAI.Geometry.Hirsch.Assembly.phase`, `OAI.Geometry.Hirsch.Assembly.scale`, `OAI.Geometry.Hirsch.Assembly.smallLower`, `OAI.Geometry.Hirsch.Assembly.smallUpper`, `OAI.Geometry.Hirsch.Assembly.sparse`, `OAI.Geometry.Hirsch.Bank`, `OAI.Geometry.Hirsch.Bank.Drives`, `OAI.Geometry.Hirsch.Bank.Hard`, `OAI.Geometry.Hirsch.Bank.Schedules`, `OAI.Geometry.Hirsch.Bank.Tracer`, `OAI.Geometry.Hirsch.Blocking`, `OAI.Geometry.Hirsch.Blocking.Covers`, `OAI.Geometry.Hirsch.Blocking.UnitWeights`, `OAI.Geometry.Hirsch.Blocking.admissible`, `OAI.Geometry.Hirsch.Blocking.capped`, `OAI.Geometry.Hirsch.Blocking.certified`, `OAI.Geometry.Hirsch.Blocking.normalize`, `OAI.Geometry.Hirsch.Blocking.nullspace`, `OAI.Geometry.Hirsch.Blocking.prune`, `OAI.Geometry.Hirsch.Blocking.restriction`, `OAI.Geometry.Hirsch.Blocking.retained`, `OAI.Geometry.Hirsch.Blocking.slack`, `OAI.Geometry.Hirsch.Blocking.slice`, `OAI.Geometry.Hirsch.Blocking.support`, `OAI.Geometry.Hirsch.Blocking.system`, `OAI.Geometry.Hirsch.Blocking.thin`, `OAI.Geometry.Hirsch.Blocking.total`, `OAI.Geometry.Hirsch.Blocking.weight`, `OAI.Geometry.Hirsch.Broken`, `OAI.Geometry.Hirsch.CapLemma`, `OAI.Geometry.Hirsch.CappedSeed`, `OAI.Geometry.Hirsch.Coloring`, `OAI.Geometry.Hirsch.Coloring.Anchor` and 754 more.
--
--   **Sources.** They come from these modules of lean/OAI/Geometry, in whole or in part: `Hirsch_Actions`, `Hirsch_Admissibility`, `Hirsch_Agreement`, `Hirsch_Assembly`, `Hirsch_Asymptotics`, `Hirsch_Atlas`, `Hirsch_Bands`, `Hirsch_Barriers`, `Hirsch_Bins`, `Hirsch_Blocking`, `Hirsch_Board`, `Hirsch_Budgets`, `Hirsch_Calibration`, `Hirsch_Carriers`, `Hirsch_Clock`, `Hirsch_ClockTransfer`, `Hirsch_Cluster`, `Hirsch_Compatibility`, `Hirsch_Compiler`, `Hirsch_Completion`, `Hirsch_Compressed`, `Hirsch_Contest`, `Hirsch_Counting`, `Hirsch_Crossing`, `Hirsch_CutLinks`, `Hirsch_CutLoss`, `Hirsch_CutMass`, `Hirsch_CutOrder`, `Hirsch_CutPaths`, `Hirsch_CutSearch`, `Hirsch_Decoration`, `Hirsch_Dilation`, `Hirsch_Direction`, `Hirsch_DriverBudget`, `Hirsch_Elimination`, `Hirsch_Emissions`, `Hirsch_Endpoints`, `Hirsch_Envelopes`, `Hirsch_Episode`, `Hirsch_Faces`, `Hirsch_Floors`, `Hirsch_Foil`, `Hirsch_Footprint`, `Hirsch_Forest`, `Hirsch_Frequency`, `Hirsch_Fresh`, `Hirsch_Generic`, `Hirsch_Grid`, `Hirsch_Growth`, `Hirsch_Hitting`, `Hirsch_Interpolation`, `Hirsch_Iteration`, `Hirsch_JointGates`, `Hirsch_Law`, `Hirsch_Layers`, `Hirsch_Leaves`, `Hirsch_Ledger`, `Hirsch_Legs`, `Hirsch_Levels`, `Hirsch_LiftTrip`, `Hirsch_LocalBits`, `Hirsch_LocalBooks`, `Hirsch_LocalRows`, `Hirsch_LocalTests`, `Hirsch_Locality`, `Hirsch_Machine`, `Hirsch_Mean`, `Hirsch_Merge`, `Hirsch_ModulePlan`, `Hirsch_ModuleRows`, `Hirsch_ModuleSupport`, `Hirsch_ModuleVertex`, `Hirsch_Modules`, `Hirsch_Motions`, `Hirsch_Multiscale`, `Hirsch_Names`, `Hirsch_Neighborhood`, `Hirsch_Nesting`, `Hirsch_Network`, `Hirsch_Normalization`, `Hirsch_Occurrences`, `Hirsch_Outputs`, `Hirsch_Overlay`, `Hirsch_Padding`, `Hirsch_PairWeight`, `Hirsch_Palette`, `Hirsch_Panels`, `Hirsch_Parameters`, `Hirsch_PathSlack`, `Hirsch_Paths`, `Hirsch_Perturbation`, `Hirsch_Pins`, `Hirsch_Plate`, `Hirsch_Polytope`, `Hirsch_Potential`, `Hirsch_Prices`, `Hirsch_Primary`, `Hirsch_ProbeStability`, `Hirsch_Product`, `Hirsch_Programs`, `Hirsch_Projection`, `Hirsch_ProjectionRows`, `Hirsch_Propagation`, `Hirsch_Pruning`, `Hirsch_RawBits`, `Hirsch_Rays`, `Hirsch_Readings`, `Hirsch_Realization`, `Hirsch_RedSlacks`, `Hirsch_Redirect`, `Hirsch_Reduction`, `Hirsch_Refinement`, `Hirsch_Regular`, `Hirsch_Relabel`, `Hirsch_Resampling`, `Hirsch_ResourceTransfer`, `Hirsch_Restriction`, `Hirsch_Route`, `Hirsch_Samples`, `Hirsch_Scales`, `Hirsch_Scene`, `Hirsch_Scheduler`, `Hirsch_Screening`, `Hirsch_Screens`, `Hirsch_Signatures`, `Hirsch_Sizing`, `Hirsch_Slots`, `Hirsch_Span`, `Hirsch_SpineBounds`, `Hirsch_Stability`, `Hirsch_Stages`, `Hirsch_StateCuts`, `Hirsch_StateSequence`, `Hirsch_StateVertex`, `Hirsch_Statements`, `Hirsch_Stencil`, `Hirsch_Stock`, `Hirsch_Straddlers`, `Hirsch_Straightening`, `Hirsch_Switch`, `Hirsch_Tags`, `Hirsch_Terms`, `Hirsch_Thinning`, `Hirsch_Tournament`, `Hirsch_Tracer`, `Hirsch_Tracks`, `Hirsch_Traversals`, `Hirsch_Tuning`, `Hirsch_UpperHull`, `Hirsch_Visibility`, `Hirsch_Windows`, `Hirsch_Word`.
--
--   **Imports.** It imports the published bundle `Def_OAIHirschPolytopes`.
--
--   **Imported by** (directly, in this split): the statements `OAI.Geometry.Hirsch.capped`, `OAI.Geometry.Hirsch.finiteScale` and `OAI.Geometry.Hirsch.scheduler`; the proofs of `OAI.Geometry.Hirsch.capped`, `OAI.Geometry.Hirsch.finiteScale`, `OAI.Geometry.Hirsch.main`, `OAI.Geometry.Hirsch.not_polynomialHirsch`, `OAI.Geometry.Hirsch.scheduler`, `OAI.Geometry.Hirsch.theorem_1_1` and `OAI.Geometry.Hirsch.theorem_1_2`.
-- source:
--   OpenAI, Superpolynomial graph diameter of simple polytopes, OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 380; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Superpolynomial-graph-diameter-of-simple-polytopes-November-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Geometry at commit 3344da5

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Vandermonde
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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Definitions.hex_75.hex_ed.Def_OAIHirschPolytopes

section
-- module Solutions.OAIQ553HI.Compat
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
theorem dite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : c) :
    dite c a b = a h := dif_pos h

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
-- module Solutions.OAIQ553HI.Hirsch_Faces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Filter Module
open scoped Topology

namespace OAI.Geometry.Hirsch

variable {Space : Type} [AddCommGroup Space] [Module ℝ Space]

namespace System

variable {Row : Type} (sys : System Space Row)

def active (point : Space) : Set Row :=
  {row | sys.normal row point = sys.rhs row}

def locus (rows : Set Row) : Set Space :=
  {point ∈ sys.body | rows ⊆ sys.active point}

def directions (rows : Set Row) : Submodule ℝ Space :=
  ⨅ row ∈ rows, (sys.normal row).ker

theorem mem_directions {rows : Set Row} {dir : Space} :
    dir ∈ sys.directions rows ↔ ∀ row ∈ rows, sys.normal row dir = 0 := by
  simp [directions, LinearMap.mem_ker]

variable {sys} {first last point dir : Space} {rows : Set Row}

theorem sub_mem_directions (hf : rows ⊆ sys.active first) (hl : rows ⊆ sys.active last) :
    first - last ∈ sys.directions rows := by
  refine sys.mem_directions.mpr fun row hr => ?_
  rw [map_sub, show sys.normal row first = _ from hf hr,
    show sys.normal row last = _ from hl hr, sub_self]

theorem vectorSpan_locus_le :
    vectorSpan ℝ (sys.locus rows) ≤ sys.directions rows := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨first, hf, last, hl, rfl⟩
  exact sub_mem_directions hf.2 hl.2

theorem convex_body (sys : System Space Row) : Convex ℝ sys.body := by
  intro first hf last hl left right hleft hright hsum row
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  calc
    _ = left * sys.rhs row + right * sys.rhs row := by rw [← add_mul, hsum, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hf row) hleft)
      (mul_le_mul_of_nonneg_left (hl row) hright)

theorem active_openSegment (hf : first ∈ sys.body) (hl : last ∈ sys.body)
    (hp : point ∈ openSegment ℝ first last) :
    sys.active point = sys.active first ∩ sys.active last := by
  obtain ⟨left, right, hleft, hright, hsum, rfl⟩ := hp
  ext row
  simp only [active, mem_ofPred_eq, mem_inter_iff, map_add, map_smul, smul_eq_mul]
  have eqn : left * sys.rhs row + right * sys.rhs row = sys.rhs row := by
    rw [← add_mul, hsum, one_mul]
  constructor
  · intro heq
    constructor
    · apply le_antisymm _ (hf row)
      apply le_of_mul_le_mul_left _ hleft
      linarith [mul_le_mul_of_nonneg_left (hl row) hright.le]
    · apply le_antisymm _ (hl row)
      apply le_of_mul_le_mul_left _ hright
      linarith [mul_le_mul_of_nonneg_left (hf row) hleft.le]
  · rintro ⟨he, he'⟩
    rw [he, he', eqn]

variable [Finite Row]

theorem step (hp : point ∈ sys.body)
    (hd : ∀ row ∈ sys.active point, 0 ≤ sys.normal row dir) :
    ∃ scale : ℝ, 0 < scale ∧ point + scale • dir ∈ sys.body ∧
      sys.active (point + scale • dir) =
        {row ∈ sys.active point | sys.normal row dir = 0} := by
  have hev : ∀ᶠ scale : ℝ in 𝓝 0, ∀ row ∉ sys.active point,
      sys.rhs row < sys.normal row (point + scale • dir) := by
    apply eventually_all.mpr
    intro row
    by_cases hr : row ∈ sys.active point
    · exact Eventually.of_forall fun _ hn => (hn hr).elim
    have hlt : sys.rhs row < sys.normal row point := lt_of_le_of_ne (hp row) (Ne.symm hr)
    have hc : Continuous (fun scale : ℝ => sys.normal row point + scale * sys.normal row dir) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hh := hc.continuousAt (x := (0 : ℝ))
    filter_upwards [hh.eventually (eventually_gt_nhds (by simpa using hlt))] with scale hs _
    simpa using hs
  obtain ⟨scale, hs, he⟩ := (eventually_mem_nhdsWithin.and
    (hev.filter_mono nhdsWithin_le_nhds) : ∀ᶠ scale in 𝓝[>] (0 : ℝ), scale ∈ Ioi 0 ∧ _).exists
  change 0 < scale at hs
  refine ⟨scale, hs, ?_, ?_⟩
  · intro row
    by_cases hr : row ∈ sys.active point
    · rw [map_add, map_smul, smul_eq_mul, show sys.normal row point = _ from hr]
      exact le_add_of_nonneg_right (mul_nonneg hs.le (hd row hr))
    · exact (he row hr).le
  · ext row
    by_cases hr : row ∈ sys.active point
    · change sys.normal row point = sys.rhs row at hr
      simp [active, hr, hs.ne']
    · exact iff_of_false (he row hr).ne' (fun hh => hr hh.1)

theorem step_directions (hp : point ∈ sys.body) (hd : dir ∈ sys.directions (sys.active point)) :
    ∃ scale : ℝ, 0 < scale ∧ point + scale • dir ∈ sys.locus (sys.active point) := by
  have hz := sys.mem_directions.mp hd
  obtain ⟨scale, hs, hf, he⟩ := step hp (fun row hr => (hz row hr).ge)
  exact ⟨scale, hs, hf, he.symm ▸ fun row hr => ⟨hr, hz row hr⟩⟩

theorem vectorSpan_active (hp : point ∈ sys.body) :
    vectorSpan ℝ (sys.locus (sys.active point)) = sys.directions (sys.active point) := by
  apply le_antisymm vectorSpan_locus_le
  intro dir hd
  obtain ⟨scale, hs, hf⟩ := step_directions hp hd
  have hh := vsub_mem_vectorSpan ℝ hf (show point ∈ sys.locus (sys.active point) from ⟨hp, Subset.rfl⟩)
  rw [vsub_eq_sub, add_sub_cancel_left] at hh
  simpa [smul_smul, hs.ne'] using (vectorSpan ℝ _).smul_mem scale⁻¹ hh

theorem locus_minimal {face : Set Space} (he : IsExtreme ℝ sys.body face) (hp : point ∈ face) :
    sys.locus (sys.active point) ⊆ face := by
  intro first hf
  obtain ⟨scale, hs, hl⟩ := step_directions (he.subset hp)
    (sub_mem_directions (first := point) Subset.rfl hf.2)
  apply he.left_mem_of_mem_openSegment hf.1 hl.1 hp
  have hpos : 0 < 1 + scale := by linarith
  refine ⟨scale / (1 + scale), 1 / (1 + scale), div_pos hs hpos,
    div_pos one_pos hpos, by rw [← add_div, add_comm scale, div_self hpos.ne'], ?_⟩
  match_scalars <;> field_simp
  ring

theorem vertex_iff (hp : point ∈ sys.body) :
    point ∈ sys.body.extremePoints ℝ ↔ sys.directions (sys.active point) = ⊥ := by
  rw [← vectorSpan_active hp, vectorSpan_eq_bot_iff_subsingleton]
  constructor
  · intro hv
    have he : IsExtreme ℝ sys.body {point} :=
      ⟨singleton_subset_iff.mpr hp, by rintro _ hf _ hl _ rfl hs; exact hv.2 hf hl hs⟩
    exact subsingleton_singleton.anti (locus_minimal he (mem_singleton point))
  · intro hh
    refine ⟨hp, fun _ hf _ hl hs => hh ?_ ⟨hp, Subset.rfl⟩⟩
    exact ⟨hf, (active_openSegment hf hl hs).subset.trans inter_subset_left⟩

end System
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Regular
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module

namespace OAI.Geometry.Hirsch.System

variable {Space Row : Type} [AddCommGroup Space] [Module ℝ Space]
variable (sys : System Space Row)

def evaluation (rows : Set Row) : Space →ₗ[ℝ] (rows → ℝ) :=
  LinearMap.pi fun row => sys.normal row

theorem ker_evaluation (rows : Set Row) :
    (sys.evaluation rows).ker = sys.directions rows := by
  ext dir
  simp [evaluation, mem_directions, funext_iff]

def Regular : Prop :=
  ∀ point ∈ sys.body, ∀ values : Row → ℝ,
    ∃ dir, ∀ row ∈ sys.active point, sys.normal row dir = values row

def used : Set Row := {row | ∃ point ∈ sys.body, row ∈ sys.active point}

def wall (row : Row) : Set Space := sys.locus {row}

variable {sys} {point : Space} {rows : Set Row}

theorem Regular.surjective (reg : sys.Regular) (hp : point ∈ sys.body)
    (hr : rows ⊆ sys.active point) : Function.Surjective (sys.evaluation rows) := by
  classical
  intro values
  obtain ⟨dir, hd⟩ := reg point hp fun row => if hh : row ∈ rows then values ⟨row, hh⟩ else 0
  refine ⟨dir, funext fun row => ?_⟩
  simpa [evaluation] using hd row (hr row.property)

end OAI.Geometry.Hirsch.System
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Polytope
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module

namespace OAI.Geometry.Hirsch

attribute [instance] Polytope.group Polytope.moduleSpace Polytope.finiteDim Polytope.finiteRow

namespace Polytope

variable (poly : Polytope)

instance instNonemptyV : Nonempty poly.V := poly.compact.extremePoints_nonempty poly.nonempty |>.to_subtype

end Polytope
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Product
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module

namespace OAI.Geometry.Hirsch

namespace Polytope

variable (left right : Polytope)

def productSystem : System (left.Space × right.Space) (left.Row ⊕ right.Row) where
  normal := Sum.elim (fun row => (left.sys.normal row).comp (LinearMap.fst ℝ _ _))
    (fun row => (right.sys.normal row).comp (LinearMap.snd ℝ _ _))
  rhs := Sum.elim left.sys.rhs right.sys.rhs

theorem productBody : (left.productSystem right).body = left.body ×ˢ right.body := by
  ext point
  constructor
  · exact fun hh => ⟨fun row => hh (.inl row), fun row => hh (.inr row)⟩
  · rintro ⟨hl, hr⟩ (row | row)
    · exact hl row
    · exact hr row

def product : Polytope where
  Space := left.Space × right.Space
  Coord := left.Coord ⊕ right.Coord
  basis := left.basis.prod right.basis
  Row := left.Row ⊕ right.Row
  sys := left.productSystem right
  rationalNormal := by
    rintro (row | row) (coord | coord)
    · simpa [productSystem] using left.rationalNormal row coord
    · exact ⟨0, by simp [productSystem]⟩
    · exact ⟨0, by simp [productSystem]⟩
    · simpa [productSystem] using right.rationalNormal row coord
  rationalRhs := by
    rintro (row | row)
    · exact left.rationalRhs row
    · exact right.rationalRhs row
  compact := by rw [productBody]; exact left.compact.prod right.compact
  nonempty := by rw [productBody]; exact left.nonempty.prod right.nonempty

theorem product_vertices : (left.productSystem right).body.extremePoints ℝ =
    left.body.extremePoints ℝ ×ˢ right.body.extremePoints ℝ := by
  rw [productBody, extremePoints_prod]

def pair (first : left.V) (second : right.V) : (left.product right).V :=
  ⟨(first.val, second.val), (left.product_vertices right).symm ▸ ⟨first.property, second.property⟩⟩

def project (point : (left.product right).V) : left.V :=
  ⟨point.val.1, ((left.product_vertices right).subset point.property).1⟩

def productObjective (obj : left.Objective) : (left.product right).Objective where
  lin := obj.lin.comp (LinearMap.fst ℝ _ _)
  low := left.pair right obj.low (Classical.arbitrary _)
  high := left.pair right obj.high (Classical.arbitrary _)
  bounds point hp := obj.bounds point.1 ((left.productBody right).subset hp).1
  positive := obj.positive

end Polytope
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Padding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module

namespace OAI.Geometry.Hirsch

theorem System.isClosed_body {Space Row : Type} [NormedAddCommGroup Space]
    [NormedSpace ℝ Space] [FiniteDimensional ℝ Space] (sys : System Space Row) :
    IsClosed sys.body := by
  simp only [System.body, ofPred_forall]
  exact isClosed_iInter fun row =>
    isClosed_le continuous_const (sys.normal row).continuous_of_finiteDimensional

namespace Polygon

variable {count : ℕ}

def slope (idx : Fin count) : ℝ := 2 * idx.val - 1

def cap (count : ℕ) : ℝ := (2 * (count : ℝ)) ^ 2 + 1

def system (count : ℕ) : System (ℝ × ℝ) (Option (Fin count)) where
  normal
    | none => -LinearMap.snd ℝ ℝ ℝ
    | some idx => LinearMap.snd ℝ ℝ ℝ - slope idx • LinearMap.fst ℝ ℝ ℝ
  rhs
    | none => -cap count
    | some idx => -(slope idx)^2

theorem sq_lt_cap (idx : Fin count) : slope idx ^ 2 < cap count := by
  have hh : (idx.val : ℝ) + 1 ≤ count := by exact_mod_cast idx.isLt
  have hn : (0 : ℝ) ≤ idx.val := Nat.cast_nonneg _
  unfold slope cap
  nlinarith

theorem used : (system count).used = univ := by
  apply eq_univ_of_forall
  rintro (_ | idx)
  · refine ⟨(0, cap count), ?_, rfl⟩
    rintro (_ | idx)
    · exact le_rfl
    · change -slope idx ^ 2 ≤ cap count - slope idx * 0
      nlinarith [sq_lt_cap idx]
  · refine ⟨(2 * slope idx, slope idx ^ 2), ?_, ?_⟩
    · rintro (_ | other)
      · exact neg_le_neg (sq_lt_cap idx).le
      · change -slope other ^ 2 ≤ slope idx ^ 2 - slope other * (2 * slope idx)
        nlinarith [sq_nonneg (slope other - slope idx)]
    · change slope idx ^ 2 - slope idx * (2 * slope idx) = -slope idx ^ 2
      ring

theorem compact (hc : 2 ≤ count) : IsCompact (system count).body := by
  let bound := cap count + 1
  apply (isCompact_Icc (a := (-bound, -bound)) (b := (bound, bound))).of_isClosed_subset
    (system count).isClosed_body
  intro point hp
  have hl := hp (some ⟨0, by omega⟩)
  have hr := hp (some ⟨1, by omega⟩)
  have ht := hp none
  simp [system, slope] at hl hr ht
  have hn : 0 ≤ cap count := by unfold cap; positivity
  change (-bound ≤ point.1 ∧ -bound ≤ point.2) ∧ (point.1 ≤ bound ∧ point.2 ≤ bound)
  dsimp [bound]
  constructor <;> constructor <;> linarith

def poly (count : ℕ) (hc : 2 ≤ count) : Polytope where
  Space := ℝ × ℝ
  Coord := Unit ⊕ Unit
  basis := (Basis.singleton Unit ℝ).prod (Basis.singleton Unit ℝ)
  Row := Option (Fin count)
  sys := system count
  rationalNormal := by
    rintro (_ | idx) (coord | coord)
    · exact ⟨0, by simp [system]⟩
    · exact ⟨-1, by simp [system]⟩
    · exact ⟨-(2 * idx.val - 1), by simp [system, slope]⟩
    · exact ⟨1, by simp [system]⟩
  rationalRhs := by
    rintro (_ | idx)
    · exact ⟨-((2 * (count : ℚ)) ^ 2 + 1), by simp [system, cap]⟩
    · exact ⟨-(2 * (idx.val : ℚ) - 1)^2, by simp [system, slope]⟩
  compact := compact hc
  nonempty := by
    obtain ⟨point, hp, _⟩ := (show none ∈ (system count).used by rw [used]; trivial)
    exact ⟨point, hp⟩

end Polygon

namespace Simplex

variable {size : ℕ}

def total (size : ℕ) : (Fin size → ℝ) →ₗ[ℝ] ℝ :=
  ∑ idx, LinearMap.proj idx

@[simp] theorem total_apply (point : Fin size → ℝ) : total size point = ∑ idx, point idx := by
  simp [total, LinearMap.sum_apply]

def system (size : ℕ) : System (Fin size → ℝ) (Option (Fin size)) where
  normal
    | none => -total size
    | some idx => LinearMap.proj idx
  rhs
    | none => -1
    | some _ => 0

theorem zero_mem : 0 ∈ (system size).body := by
  rintro (_ | idx) <;> simp [system]

theorem compact : IsCompact (system size).body := by
  apply (isCompact_Icc (a := (0 : Fin size → ℝ)) (b := 1)).of_isClosed_subset
    (system size).isClosed_body
  intro point hp
  have hn : ∀ idx, 0 ≤ point idx := fun idx => hp (some idx)
  have hu : ∑ idx, point idx ≤ 1 := by simpa [system] using hp none
  exact ⟨hn, fun idx => (Finset.single_le_sum (fun other _ => hn other) (Finset.mem_univ idx)).trans hu⟩

def poly (size : ℕ) : Polytope where
  Space := Fin size → ℝ
  Coord := Fin size
  basis := Pi.basisFun ℝ _
  Row := Option (Fin size)
  sys := system size
  rationalNormal := by
    rintro (_ | idx) coord
    · exact ⟨-1, by simp [system, Pi.basisFun_apply]⟩
    · by_cases he : idx = coord
      · exact ⟨1, by simp [system, Pi.basisFun_apply, he]⟩
      · exact ⟨0, by simp [system, Pi.basisFun_apply, he]⟩
  rationalRhs := by
    rintro (_ | idx)
    · exact ⟨-1, by simp [system]⟩
    · exact ⟨0, by simp [system]⟩
  compact := compact
  nonempty := ⟨0, zero_mem⟩

end Simplex

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Perturbation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module Filter
open scoped Topology

namespace OAI.Geometry.Hirsch

variable {Space Row Coord : Type} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
  [FiniteDimensional ℝ Space] [Fintype Row]

abbrev Data (Space Row : Type) [NormedAddCommGroup Space] [NormedSpace ℝ Space] :=
  (Row → Space →L[ℝ] ℝ) × (Row → ℝ)

namespace Data

def sys (data : Data Space Row) : System Space Row :=
  ⟨fun row => (data.1 row).toLinearMap, data.2⟩

def ofSystem (sys : System Space Row) : Data Space Row :=
  (fun row => LinearMap.toContinuousLinearMap (sys.normal row), sys.rhs)

def consistent (normals : Row → Space →L[ℝ] ℝ) (rows : Set Row) :
    Submodule ℝ (Row → ℝ) where
  carrier := {rhs | ∃ point, ∀ row ∈ rows, normals row point = rhs row}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨first, hf⟩ ⟨last, hl⟩
    exact ⟨first + last, fun row hr => by simp [hf row hr, hl row hr]⟩
  smul_mem' := by
    rintro scale _ ⟨point, hp⟩
    exact ⟨scale • point, fun row hr => by simp [hp row hr]⟩

def Strict (data : Data Space Row) (point : Space) : Prop :=
  ∀ row, data.2 row < data.1 row point

end Data
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Stability
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module Filter
open scoped Topology

namespace OAI.Geometry.Hirsch

variable {Space Row Coord : Type} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
  [FiniteDimensional ℝ Space] [Fintype Row]

def System.Chain (sys : System Space Row) (allowed : Set Row → Prop)
    {len : ℕ} (pts : Fin (len + 1) → Space) : Prop :=
  (∀ idx, pts idx ∈ sys.body) ∧ ∀ idx : Fin len, ∃ rows, allowed rows ∧
    rows ⊆ sys.active (pts idx.castSucc) ∧ rows ⊆ sys.active (pts idx.succ)

def System.Cost (sys : System Space Row) (allowed : Set Row → Prop)
    (obj : Space →ₗ[ℝ] ℝ) (sep : ℝ) (cost : ℕ) : Prop :=
  ∀ len (pts : Fin (len + 1) → Space), sys.Chain allowed pts →
    sep ≤ |obj (pts 0) - obj (pts (Fin.last len))| → cost ≤ len

def System.lowDim (sys : System Space Row) (moves : ℕ) (rows : Set Row) : Prop :=
  finrank ℝ (sys.directions rows) ≤ moves

def manyRows (Space : Type) [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    (moves : ℕ) (rows : Set Row) : Prop :=
  finrank ℝ Space ≤ rows.ncard + moves

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Blocking
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module

namespace OAI.Geometry.Hirsch

abbrev Vec (Coord : Type) := Coord → ℝ
abbrev Timed (Coord : Type) := ℝ × Vec Coord

structure Blocking (Coord Row : Type) where
  coeff : Row → Vec Coord →ₗ[ℝ] ℝ
  slope : Row → ℝ
  offset : Row → ℝ
  monotone : ∀ row, Monotone (coeff row)
  positive : ∀ row, 0 < coeff row 1
  individual : ∀ coord, ∃ row, ∃ weight : ℝ, 0 < weight ∧
    coeff row = weight • LinearMap.proj coord

namespace Blocking

variable {Coord Row : Type} (block : Blocking Coord Row)

def slice (time : ℝ) : System (Vec Coord) Row :=
  ⟨block.coeff, fun row => block.slope row * time + block.offset row⟩

def system : System (Timed Coord) Row :=
  ⟨fun row => (block.coeff row).comp (LinearMap.snd ℝ _ _) -
    block.slope row • LinearMap.fst ℝ _ _, block.offset⟩

theorem mem_slice (pt : Timed Coord) :
    pt.2 ∈ (block.slice pt.1).body ↔ pt ∈ block.system.body := by
  simp [slice, system, System.body, le_sub_iff_add_le, add_comm]

theorem active_slice (pt : Timed Coord) :
    (block.slice pt.1).active pt.2 = block.system.active pt := by
  ext row
  simp [slice, system, System.active, sub_eq_iff_eq_add, add_comm]

def thin (limit : ℕ) : Set (Timed Coord) :=
  {pt ∈ block.system.body | finrank ℝ ((block.slice pt.1).directions (block.system.active pt)) ≤ limit}

variable [Fintype Coord] [Fintype Row]

def total : Vec Coord →ₗ[ℝ] ℝ := ∑ idx, LinearMap.proj idx

@[simp] theorem total_apply (vec : Vec Coord) : total vec = ∑ idx, vec idx := by
  simp [total, LinearMap.sum_apply]

def capped (margin roof : ℝ) : System (Timed Coord) (Row ⊕ Option Bool) where
  normal
    | .inl row => block.system.normal row
    | .inr none => -total.comp (LinearMap.snd ℝ _ _)
    | .inr (some false) => LinearMap.fst ℝ _ _
    | .inr (some true) => -LinearMap.fst ℝ _ _
  rhs
    | .inl row => block.system.rhs row
    | .inr none => -roof
    | .inr (some false) => -margin
    | .inr (some true) => -(1 + margin)

end Blocking
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Admissibility
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module

namespace OAI.Geometry.Hirsch

variable {Coord Row : Type}

def supported (usable : Set Coord) : Submodule ℝ (Vec Coord) where
  carrier := {vec | ∀ idx ∉ usable, vec idx = 0}
  zero_mem' := by simp
  add_mem' := fun hf hl idx hi => by simp [hf idx hi, hl idx hi]
  smul_mem' := fun _ _ hv idx hi => by simp [hv idx hi]

def supportedEquiv (usable : Set Coord) : supported usable ≃ₗ[ℝ] (usable → ℝ) := by
  classical
  exact {
    toFun := fun vec idx => vec.val idx.val
    invFun := fun vec => ⟨fun idx => if hi : idx ∈ usable then vec ⟨idx, hi⟩ else 0,
      fun idx hi => by simp [hi]⟩
    left_inv := by
      intro vec
      ext idx
      by_cases hi : idx ∈ usable
      · simp [hi]
      · simp [hi, vec.property idx hi]
    right_inv := by intro vec; ext idx; simp
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

theorem finrank_supported [Finite Coord] (usable : Set Coord) :
    finrank ℝ (supported usable) = usable.ncard := by
  let := Fintype.ofFinite usable
  rw [(supportedEquiv usable).finrank_eq, finrank_pi, fintypeCard_eq_ncard]

namespace Blocking

variable (block : Blocking Coord Row)

def support (row : Row) : Set Coord := by
  classical
  exact {idx | block.coeff row (Pi.single idx 1) ≠ 0}

def nullspace (tight : Set Row) (usable : Set Coord) : Submodule ℝ (Vec Coord) :=
  supported usable ⊓ (block.slice 0).directions tight

def certified (viable : Set Coord → Prop) (limit : ℕ) (tight : Set Row) : Prop :=
  ∃ usable, viable usable ∧ (∀ row ∈ tight, block.support row ⊆ usable) ∧
    finrank ℝ (block.nullspace tight usable) ≤ limit

def admissible (viable : Set Coord → Prop) (limit : ℕ) : Set (Timed Coord) :=
  {pt ∈ block.system.body | block.certified viable limit (block.system.active pt)}

variable {viable : Set Coord → Prop} {limit : ℕ}

theorem exists_tight [Finite Coord] (hv : ∀ usable, viable usable → limit < usable.ncard)
    {pt : Timed Coord} (hp : pt ∈ block.admissible viable limit) :
    (block.system.active pt).Nonempty := by
  obtain ⟨_, usable, hu, _, hd⟩ := hp
  by_contra hn
  have he : block.nullspace (block.system.active pt) usable = supported usable := by
    simp [nullspace, System.directions, not_nonempty_iff_eq_empty.mp hn]
  rw [he, finrank_supported] at hd
  exact (hv usable hu).not_ge hd

theorem chord {first last : Timed Coord} (hf : first ∈ block.admissible viable limit)
    (hl : last ∈ block.admissible viable limit)
    (ha : block.system.active first ⊆ block.system.active last) :
    segment ℝ first last ⊆ block.admissible viable limit := by
  rw [← insert_endpoints_openSegment, insert_subset_iff, insert_subset_iff]
  refine ⟨hf, hl, fun pt hp => ⟨block.system.convex_body.segment_subset hf.1 hl.1
    (openSegment_subset_segment _ _ _ hp), ?_⟩⟩
  rw [System.active_openSegment hf.1 hl.1 hp, inter_eq_left.mpr ha]
  exact hf.2

theorem two_chords {first mid last : Timed Coord} (hf : first ∈ block.admissible viable limit)
    (hm : mid ∈ block.admissible viable limit) (hl : last ∈ block.admissible viable limit)
    (ht : mid.1 = (first.1 + last.1) / 2)
    (hz : (1 / 2 : ℝ) • (first.2 + last.2) ≤ mid.2) :
    segment ℝ first mid ⊆ block.admissible viable limit ∧
      segment ℝ mid last ⊆ block.admissible viable limit := by
  let avg := (1 / 2 : ℝ) • first + (1 / 2 : ℝ) • last
  have ha : avg ∈ openSegment ℝ first last := ⟨_, _, by norm_num, by norm_num, by norm_num, rfl⟩
  have hb := block.system.convex_body.segment_subset hf.1 hl.1 (openSegment_subset_segment _ _ _ ha)
  have hs : block.system.active mid ⊆ block.system.active avg := by
    intro row hr
    apply le_antisymm _ (hb row)
    rw [← show block.system.normal row mid = _ from hr]
    change block.coeff row avg.2 - block.slope row * avg.1 ≤
      block.coeff row mid.2 - block.slope row * mid.1
    have he : avg.1 = mid.1 := by rw [ht]; dsimp [avg] <;> ring
    rw [he]
    exact sub_le_sub_right (block.monotone row (by simpa [avg, smul_add] using hz)) _
  rw [System.active_openSegment hf.1 hl.1 ha] at hs
  rw [segment_symm ℝ first mid]
  exact ⟨block.chord hm hf (hs.trans inter_subset_left), block.chord hm hl (hs.trans inter_subset_right)⟩

end Blocking
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Statements
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Filter

namespace OAI.Geometry.Hirsch

def MainTheorem : Prop :=
  ∀ moves : ℕ → ℕ, (∀ n, 0 < moves n) → Subpolynomial moves →
    ∃ family : ℕ → Example,
      (∀ᶠ n in atTop, let poly := (family n).poly
        Simple poly.body ∧ (graph poly.body 1).Connected ∧ poly.facetCount = n) ∧
      Subpolynomial (fun n => (family n).poly.dimension) ∧
      Superpolynomial (fun n => (family n).poly.dist (moves n)
        (family n).obj.high (family n).obj.low) ∧
      ∀ alpha : ℝ, 0 < alpha → alpha < 1 → ∀ exponent : ℝ, ∀ᶠ n : ℕ in atTop,
        ∀ first last : (family n).poly.V, (n : ℝ) ^ (-alpha) ≤ (family n).obj.gap first last →
          (n : ℝ) ^ exponent ≤ (family n).poly.dist (moves n) first last

def ExcessTheorem : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → ∃ c delta : ℝ, 0 < c ∧ 0 < delta ∧
    ∃ threshold : ℕ, ∀ d excess : ℕ, threshold ≤ min d excess →
      ∃ poly : Polytope, Simple poly.body ∧ (graph poly.body 1).Connected ∧
        poly.dimension = d ∧ poly.facetCount = d + excess ∧
        ∃ first last : poly.V,
          c * excess * min ((excess : ℝ) ^ a) ((d : ℝ) ^ b) ≤
            poly.dist ⌊((min d excess : ℕ) : ℝ) ^ delta⌋₊ first last

def PolynomialHirsch : Prop :=
  ∃ coeff power : ℕ, ∀ poly : Polytope, Simple poly.body → (graph poly.body 1).Connected →
    ∀ first last : poly.V, poly.dist 1 first last ≤ coeff * (poly.facetCount + 1) ^ power

def CappedSeed (degree scale mult : ℕ) (eta gamma : ℝ) : Prop :=
  ∃ poly : Polytope, ∃ obj : poly.Objective, poly.sys.Regular ∧
    (poly.dimension : ℝ) ≤ (scale : ℝ) ^ eta ∧
    (poly.facetCount : ℝ) ≤ mult * (scale : ℝ) ^ (1 + eta) ∧
    ∀ first last : poly.V,
      (obj.gap first last = 1 → mult * scale ^ degree ≤
        poly.dist ⌊(scale : ℝ) ^ gamma⌋₊ first last) ∧
      mult * (scale : ℝ) ^ (degree - 1 : ℕ) * max 0 (scale * obj.gap first last - 8) ≤
        poly.dist ⌊(scale : ℝ) ^ gamma⌋₊ first last

def CapLemma : Prop :=
  ∀ degree : ℕ, 2 ≤ degree → ∀ eta : ℝ, 0 < eta → eta < 1 →
    ∃ base : ℕ, 2 ≤ base ∧ ∃ gamma : ℝ, 0 < gamma ∧
      ∀ᶠ height : ℕ in atTop, ∀ mult : ℕ, 1 ≤ mult →
        CappedSeed degree (base ^ height) mult eta gamma

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Asymptotics
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Filter

namespace OAI.Geometry.Hirsch

def accuracy (stage : ℕ) : ℝ := 1 / (stage + 2 : ℝ)

def StageBound (moves n stage : ℕ) (ex : Example) : Prop :=
  ex.poly.sys.Regular ∧ ex.poly.facetCount = n ∧
    (ex.poly.dimension : ℝ) ≤ (n : ℝ) ^ accuracy stage ∧
    ∀ first last : ex.poly.V, (n : ℝ) ^ (accuracy stage - 1) ≤ ex.obj.gap first last →
      (n : ℝ) ^ (stage : ℝ) ≤ ex.poly.dist moves first last

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Crossing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module Filter

namespace OAI.Geometry.Hirsch

structure Episodes (count : ℕ) where
  left : Fin count → ℝ
  right : Fin count → ℝ
  positive : ∀ idx, 0 < left idx
  width : ∀ idx, left idx < right idx
  interior : ∀ idx, right idx < 1
  ordered : ∀ {first last}, first < last → right first < left last

def Spans (first last left right : ℝ) : Prop :=
  min first last ≤ left ∧ right ≤ max first last

def Segments {Space : Type} [AddCommGroup Space] [Module ℝ Space] (region : Set Space)
    {len : ℕ} (pts : Fin (len + 1) → Space) : Prop :=
  ∀ idx : Fin len, segment ℝ (pts idx.castSucc) (pts idx.succ) ⊆ region

def CrossingBound {Coord : Type} (region : Set (Timed Coord)) (left right : ℝ) (cost : ℕ) : Prop :=
  ∀ len (pts : Fin (len + 1) → Timed Coord), Segments region pts →
    Spans (pts 0).1 (pts (Fin.last len)).1 left right → cost ≤ len

def CrossingSeed (degree scale mult : ℕ) (eta gamma : ℝ) (episodes : Episodes scale) : Prop :=
  ∃ (Coord Row : Type) (_ : Fintype Coord) (_ : Fintype Row) (block : Blocking Coord Row),
    (Fintype.card Coord + 1 : ℕ) ≤ (scale : ℝ) ^ eta ∧
    (Fintype.card Row + 3 : ℕ) ≤ mult * (scale : ℝ) ^ (1 + eta) ∧
    let region := block.thin (⌊(scale : ℝ) ^ gamma⌋₊ + 1)
    CrossingBound region 0 1 (mult * scale ^ degree) ∧
    ∀ idx, CrossingBound region (episodes.left idx) (episodes.right idx)
      (mult * scale ^ (degree - 1) + 1)

def FiniteScale : Prop :=
  ∀ degree : ℕ, 2 ≤ degree → ∀ eta : ℝ, 0 < eta → eta < 1 →
    ∃ base : ℕ, 2 ≤ base ∧ ∃ gamma : ℝ, 0 < gamma ∧
      ∀ᶠ height : ℕ in atTop, ∀ mult : ℕ, 1 ≤ mult → ∀ episodes : Episodes (base ^ height),
        CrossingSeed degree (base ^ height) mult eta gamma episodes

def grid (scale : ℕ) (hs : 0 < scale) : Episodes scale where
  left idx := (idx.val + 1/4) / scale
  right idx := (idx.val + 3/4) / scale
  positive _ := by positivity
  width _ := by gcongr; norm_num
  interior idx := by
    apply (div_lt_one (by positivity)).mpr
    have hh : (idx.val : ℝ) + 1 ≤ scale := by exact_mod_cast idx.isLt
    linarith
  ordered := by
    intro first last hh
    apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
    have ht : (first.val : ℝ) + 1 ≤ last.val := by exact_mod_cast hh
    linarith

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Traversals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

variable {a b lo hi : ℝ} {read : ℝ → ℝ}

theorem trim_forward (hc : Continuous read) (hab : a ≤ b)
    (hl : lo < hi) (ha : read a ≤ lo) (hb : hi ≤ read b) :
    ∃ s t, a ≤ s ∧ s < t ∧ t ≤ b ∧ read s = lo ∧ read t = hi ∧
      MapsTo read (Icc s t) (Icc lo hi) := by
  have compact : ∀ u v target : ℝ, IsCompact (Icc u v ∩ read ⁻¹' {target}) :=
    fun _ _ _ => isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  obtain ⟨early, he, heq⟩ := intermediate_value_Icc hab hc.continuousOn ⟨ha.trans hl.le, hb⟩
  obtain ⟨t, ⟨⟨hat, htb⟩, ht⟩, hmin⟩ := (compact a b hi).exists_isLeast ⟨early, he, heq⟩
  change read t = hi at ht
  obtain ⟨late, he', heq'⟩ := intermediate_value_Icc hat hc.continuousOn ⟨ha, ht ▸ hl.le⟩
  obtain ⟨s, ⟨⟨has, hst⟩, hs⟩, hmax⟩ := (compact a t lo).exists_isGreatest ⟨late, he', heq'⟩
  change read s = lo at hs
  refine ⟨s, t, has, lt_of_le_of_ne hst (by grind), htb, hs, ht, ?_⟩
  rintro u ⟨hsu, hut⟩
  constructor
  · by_contra! hn
    obtain ⟨v, ⟨huv, hvt⟩, hv⟩ := intermediate_value_Icc hut hc.continuousOn ⟨hn.le, ht ▸ hl.le⟩
    have hh := hmax ⟨⟨(has.trans hsu).trans huv, hvt⟩, hv⟩
    grind
  · by_contra! hn
    obtain ⟨v, ⟨hsv, hvu⟩, hv⟩ := intermediate_value_Icc hsu hc.continuousOn ⟨hs ▸ hl.le, hn.le⟩
    have hh := hmin ⟨⟨has.trans hsv, (hvu.trans hut).trans htb⟩, hv⟩
    grind

theorem trim (hc : Continuous read) (hab : a ≤ b) (hl : lo < hi)
    (hspan : Spans (read a) (read b) lo hi) :
    ∃ s t, a ≤ s ∧ s < t ∧ t ≤ b ∧
      ((read s = lo ∧ read t = hi) ∨ (read s = hi ∧ read t = lo)) ∧
      MapsTo read (Icc s t) (Icc lo hi) := by
  rcases le_total (read a) (read b) with hle | hle
  · rw [Spans, min_eq_left hle, max_eq_right hle] at hspan
    obtain ⟨s, t, hs, hst, ht, hf, hg, hm⟩ := trim_forward hc hab hl hspan.1 hspan.2
    exact ⟨s, t, hs, hst, ht, Or.inl ⟨hf, hg⟩, hm⟩
  · rw [Spans, min_eq_right hle, max_eq_left hle] at hspan
    obtain ⟨s, t, hs, hst, ht, hf, hg, hm⟩ := trim_forward hc.neg hab (neg_lt_neg hl)
      (neg_le_neg hspan.2) (neg_le_neg hspan.1)
    exact ⟨s, t, hs, hst, ht, Or.inr ⟨neg_inj.mp hf, neg_inj.mp hg⟩,
      fun u hu => ⟨neg_le_neg_iff.mp (hm hu).2, neg_le_neg_iff.mp (hm hu).1⟩⟩

def breaks (cuts : Finset ℝ) (a b : ℝ) := (cuts.filter (· ∈ Ioo a b)).card

theorem breaks_mono (cuts : Finset ℝ) {s t : ℝ} (hs : a ≤ s) (ht : t ≤ b) :
    breaks cuts s t ≤ breaks cuts a b := by
  apply Finset.card_le_card
  simp only [Finset.subset_iff, Finset.mem_filter, mem_Ioo]
  grind

theorem breaks_split_lt (cuts : Finset ℝ) {u : ℝ} (hu : u ∈ Ioo a b) (hm : u ∈ cuts) :
    breaks cuts a u + breaks cuts u b < breaks cuts a b := by
  unfold breaks
  rw [← Finset.card_union_of_disjoint]
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    constructor
    · simp only [Finset.subset_iff, Finset.mem_union, Finset.mem_filter, mem_Ioo]
      grind
    · intro he
      have hh := Finset.mem_filter.mpr ⟨hm, hu⟩
      rw [← he] at hh
      simp at hh
  · simp only [Finset.disjoint_left, Finset.mem_filter, mem_Ioo]
    grind

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Paths
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

variable {Space : Type} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
  {region : Set Space} {a b : ℝ} {cuts : Finset ℝ} {path : ℝ → Space}

structure Broken (region : Set Space) (path : ℝ → Space) (cuts : Finset ℝ) (a b : ℝ) : Prop where
  continuous : Continuous path
  inside : MapsTo path (Icc a b) region
  chord : ∀ s t, a ≤ s → s ≤ t → t ≤ b → breaks cuts s t = 0 →
    segment ℝ (path s) (path t) ⊆ path '' Icc s t

def line (first last : Space) (stop t : ℝ) := (stop - t) • (first - last) + last

inductive Links (region : Set Space) : ℕ → Space → Space → Prop
  | nil (pt) : Links region 0 pt pt
  | cons {len first next last} (hs : segment ℝ first next ⊆ region)
      (tail : Links region len next last) : Links region (len + 1) first last

theorem Links.append {m n : ℕ} {first mid last : Space}
    (hf : Links region m first mid) (hl : Links region n mid last) :
    Links region (m + n) first last := by
  induction hf with
  | nil => simpa
  | cons hs _ ih => simpa [Nat.succ_add] using Links.cons hs (ih hl)

theorem Links.segments {len : ℕ} {first last : Space} (hh : Links region len first last) :
    ∃ pts : Fin (len + 1) → Space, Segments region pts ∧ pts 0 = first ∧ pts (Fin.last len) = last := by
  induction hh with
  | nil pt => exact ⟨fun _ => pt, fun idx => idx.elim0, rfl, rfl⟩
  | @cons len first next last hs _ ih =>
    obtain ⟨pts, hp, hl, hr⟩ := ih
    refine ⟨Fin.cons first pts, ?_, Fin.cons_zero .., by simpa using hr⟩
    refine Fin.cases ?_ (fun idx => ?_)
    · simpa [hl] using hs
    · simpa only [Fin.castSucc_succ, Fin.cons_succ] using hp idx

theorem links_of_breaks (factor : ℕ) (hab : a ≤ b)
    (hh : ∀ s t, a ≤ s → s ≤ t → t ≤ b → breaks cuts s t = 0 →
      ∃ len ≤ factor, Links region len (path s) (path t)) :
    ∃ len ≤ factor * (breaks cuts a b + 1), Links region len (path a) (path b) := by
  generalize he : breaks cuts a b = count
  induction count using Nat.strong_induction_on generalizing a b with
  | h count ih =>
    by_cases hz : count = 0
    · simpa [hz] using hh a b le_rfl hab le_rfl (he.trans hz)
    obtain ⟨mid, hm⟩ := Finset.card_pos.mp (show 0 < breaks cuts a b by omega)
    obtain ⟨hm, hu⟩ := Finset.mem_filter.mp hm
    have hl := breaks_split_lt cuts hu hm
    obtain ⟨m, hm', hf⟩ := ih (breaks cuts a mid) (by omega) hu.1.le
      (fun s t hs hst ht => hh s t hs hst (ht.trans hu.2.le)) rfl
    obtain ⟨n, hn, hg⟩ := ih (breaks cuts mid b) (by omega) hu.2.le
      (fun s t hs => hh s t (hu.1.le.trans hs)) rfl
    refine ⟨m + n, (Nat.add_le_add hm' hn).trans ?_, hf.append hg⟩
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Episode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

variable {Coord : Type} [Fintype Coord] {region : Set (Timed Coord)}
  {path : ℝ → Timed Coord} {cuts : Finset ℝ} {a b lo hi : ℝ} {cost : ℕ}

theorem CrossingBound.links (hc : CrossingBound region lo hi cost)
    {len : ℕ} {first last : Timed Coord} (hl : Links region len first last)
    (hs : Spans first.1 last.1 lo hi) : cost ≤ len := by
  obtain ⟨pts, hp, he, he'⟩ := hl.segments
  exact hc _ _ hp (by rwa [he, he'])

def Transfer (region : Set (Timed Coord)) (read : Timed Coord → ℝ)
    (phase : Set ℝ) (lo hi : ℝ) (cost : ℕ) : Prop :=
  ∀ path cuts a b, Broken region path cuts a b → a ≤ b →
    MapsTo (fun t => (path t).1) (Icc a b) phase →
    Spans (read (path a)) (read (path b)) lo hi → cost ≤ breaks cuts a b

theorem transfer_of_chords {Inner : Type} [Fintype Inner] {inner : Set (Timed Inner)}
    {read : Timed Coord → ℝ} (hc : Continuous read) (image : Timed Coord → Timed Inner)
    {phase : Set ℝ} {left right : ℝ} (hw : left < right) (hl : lo ≤ left) (hr : right ≤ hi)
    (start : ∀ pt ∈ region, read pt = left → (image pt).1 = 0)
    (finish : ∀ pt ∈ region, read pt = right → (image pt).1 = 1)
    (chords : ∀ first last, (∀ pt ∈ segment ℝ first last, pt ∈ region ∧ pt.1 ∈ phase ∧
      read pt ∈ Icc left right) → ∃ len ≤ 2, Links inner len (image first) (image last))
    (bound : CrossingBound inner 0 1 (2 * cost + 1)) : Transfer region read phase lo hi cost := by
  intro path cuts a b hp hab hphase hspan
  obtain ⟨s, t, hs, hst, ht, hor, hm⟩ := trim (hc.comp hp.continuous) hab hw
    ⟨hspan.1.trans hl, hr.trans hspan.2⟩
  have hmap : ∀ u ∈ Icc s t, path u ∈ region ∧ (path u).1 ∈ phase ∧ read (path u) ∈ Icc left right := by
    intro u hu
    have hv := Icc_subset_Icc hs ht hu
    exact ⟨hp.inside hv, hphase hv, hm hu⟩
  obtain ⟨len, hlen, hlinks⟩ := links_of_breaks (path := image ∘ path) (cuts := cuts)
    (region := inner) 2 hst.le (by
      intro u v hu huv hv hz
      apply chords
      intro pt hpt
      obtain ⟨w, hh, rfl⟩ := hp.chord u v (hs.trans hu) huv (hv.trans ht) hz hpt
      exact hmap w (Icc_subset_Icc hu hv hh))
  have hf := (hmap s ⟨le_rfl, hst.le⟩).1
  have hg := (hmap t ⟨hst.le, le_rfl⟩).1
  have he := bound.links hlinks (by
    change Spans (image (path s)).1 (image (path t)).1 0 1
    rcases hor with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · simp [Spans, start _ hf hx, finish _ hg hy]
    · simp [Spans, finish _ hf hx, start _ hg hy])
  have := breaks_mono cuts hs ht
  omega

structure Phases where
  bandLeft : ℝ
  earlyEnd : ℝ
  lateStart : ℝ
  bandRight : ℝ
  early : bandLeft < earlyEnd
  ordered : earlyEnd < lateStart
  late : lateStart < bandRight

def Phases.overlapLeft (ph : Phases) (side : Bool) := if side then ph.lateStart else ph.bandLeft
def Phases.overlapRight (ph : Phases) (side : Bool) := if side then ph.bandRight else ph.earlyEnd

structure Driver (region : Set (Timed Coord)) (lo hi : ℝ) (buckets windows cost : ℕ) where
  phase : Fin buckets → Phases
  contained : ∀ bucket, lo < (phase bucket).bandLeft ∧ (phase bucket).bandRight < hi
  read : Fin buckets → Timed Coord → ℝ
  continuous : ∀ bucket, Continuous (read bucket)
  work : Episodes windows
  anchors : ∀ first ∈ region, ∀ last ∈ region, first.1 = lo → last.1 = hi →
    ∃ bucket, ∀ idx, Spans (read bucket first) (read bucket last) (work.left idx) (work.right idx)
  early : ∀ bucket idx, Transfer region (read bucket) (Icc lo (phase bucket).earlyEnd)
    (work.left idx) (work.right idx) cost
  late : ∀ bucket idx, Transfer region (read bucket) (Icc (phase bucket).lateStart hi)
    (work.left idx) (work.right idx) cost
  band : ∀ bucket idx, Transfer region (read bucket) (Icc (phase bucket).bandLeft (phase bucket).bandRight)
    (work.left idx) (work.right idx) cost

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Tracer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

namespace Tracer

variable (marks : Finset ℝ) (Coord : Type)

abbrev Piece := Option (marks × Bool)

def cut : Piece marks → Finset ℝ
  | none => ∅
  | some (mark, false) => marks.filter (· < mark.val)
  | some (mark, true) => marks.filter (· ≤ mark.val)

def floor (time : ℝ) : ℝ := ∑ mark ∈ marks, max 0 (time - mark)

def height (piece : Piece marks) (time : ℝ) : ℝ :=
  ∑ mark ∈ cut marks piece, (time - mark)

def block : Blocking Coord (Coord × Piece marks) where
  coeff row := LinearMap.proj row.1
  slope row := (cut marks row.2).card
  offset row := -∑ mark ∈ cut marks row.2, mark
  monotone row := fun _ _ hh => hh row.1
  positive _ := zero_lt_one
  individual idx := ⟨(idx, none), 1, one_pos, (one_smul _ _).symm⟩

end Tracer
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Programs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module

namespace OAI.Geometry.Hirsch

structure Program where
  Coord : Type
  [finite : Fintype Coord]
  viable : Set Coord → Prop
  allViable : viable univ
  ancestors : Coord → Set Coord
  self_mem : ∀ idx, idx ∈ ancestors idx

attribute [instance] Program.finite

namespace Program

def closure (prog : Program) (support : Set prog.Coord) : Set prog.Coord :=
  ⋃ idx ∈ support, prog.ancestors idx

def Large (prog : Program) (limit : ℕ) : Prop :=
  ∀ usable, prog.viable usable → limit < usable.ncard

variable {Index : Type} [Fintype Index] (seq : Index → Program)

abbrev join : Program where
  Coord := Σ idx, (seq idx).Coord
  viable usable := ∀ idx, (seq idx).viable (@Sigma.mk _ (fun i => (seq i).Coord) idx ⁻¹' usable)
  allViable idx := (seq idx).allViable
  ancestors idx := @Sigma.mk _ (fun i => (seq i).Coord) idx.1 '' (seq idx.1).ancestors idx.2
  self_mem idx := ⟨idx.2, (seq idx.1).self_mem _, rfl⟩

end Program

structure Package where
  prog : Program
  Row : Type
  [finiteRow : Fintype Row]
  block : Blocking prog.Coord Row

attribute [instance] Package.finiteRow

namespace Package

def size (pkg : Package) := Fintype.card pkg.prog.Coord
def rows (pkg : Package) := Fintype.card pkg.Row
def region (pkg : Package) (limit : ℕ) := pkg.block.admissible pkg.prog.viable limit
def span (pkg : Package) (row : pkg.Row) := (pkg.prog.closure (pkg.block.support row)).ncard

variable {Index : Type} [Fintype Index] (seq : Index → Package)

abbrev Coords := Σ idx, (seq idx).prog.Coord
abbrev Rows := Σ idx, (seq idx).Row

def project (idx : Index) : Vec (Coords seq) →ₗ[ℝ] Vec (seq idx).prog.Coord :=
  LinearMap.funLeft ℝ ℝ (@Sigma.mk _ (fun i => (seq i).prog.Coord) idx)

def projectPoint (idx : Index) : Timed (Coords seq) →ₗ[ℝ] Timed (seq idx).prog.Coord :=
  LinearMap.prodMap LinearMap.id (project seq idx)

def embed (idx : Index) : Vec (seq idx).prog.Coord →ₗ[ℝ] Vec (Coords seq) := by
  classical
  exact LinearMap.pi fun coord => (LinearMap.proj coord.2).comp
    ((LinearMap.proj coord.1).comp (LinearMap.single ℝ (fun i => Vec (seq i).prog.Coord) idx))

omit [Fintype Index] in
theorem project_embed (idx : Index) (dir : Vec (seq idx).prog.Coord) :
    project seq idx (embed seq idx dir) = dir := by
  classical
  ext coord
  simp [project, embed]

omit [Fintype Index] in
theorem project_embed_ne {idx other : Index} (hn : other ≠ idx) (dir : Vec (seq idx).prog.Coord) :
    project seq other (embed seq idx dir) = 0 := by
  classical
  ext coord
  simp [project, embed, hn]

def combined : Blocking (Coords seq) (Rows seq) where
  coeff row := ((seq row.1).block.coeff row.2).comp (project seq row.1)
  slope row := (seq row.1).block.slope row.2
  offset row := (seq row.1).block.offset row.2
  monotone row := fun _ _ hh => (seq row.1).block.monotone row.2 (fun _ => hh _)
  positive row := (seq row.1).block.positive row.2
  individual := by
    rintro ⟨idx, coord⟩
    obtain ⟨row, weight, hw, he⟩ := (seq idx).block.individual coord
    refine ⟨⟨idx, row⟩, weight, hw, ?_⟩
    dsimp only
    rw [he]
    rfl

abbrev join : Package where
  prog := Program.join fun idx => (seq idx).prog
  Row := Rows seq
  block := combined seq

omit [Fintype Index] in
theorem support_combined (idx : Index) (row : (seq idx).Row) :
    (combined seq).support ⟨idx, row⟩ =
      @Sigma.mk _ (fun i => (seq i).prog.Coord) idx '' (seq idx).block.support row := by
  classical
  let : DecidableEq (Coords seq) := Classical.typeDecidableEq _
  ext ⟨other, coord⟩
  by_cases he : other = idx
  · subst other
    have hh : project seq idx (Pi.single ⟨idx, coord⟩ 1) = Pi.single coord 1 := by
      ext target
      simp [project, Pi.single_apply]
    simp [Blocking.support, combined]
    exact not_congr (congrArg (fun dir => (seq idx).block.coeff row dir = 0) hh).to_iff
  · have hh : project seq idx (Pi.single ⟨other, coord⟩ 1) = 0 := by
      ext target
      simp [project, Ne.symm he]
    simp [Blocking.support, combined, Ne.symm he]
    exact (congrArg ((seq idx).block.coeff row) hh).trans (map_zero _)

theorem join_admissible {limit : ℕ} {pt : Timed (Coords seq)}
    (hp : pt ∈ (join seq).region limit) (idx : Index) :
    projectPoint seq idx pt ∈ (seq idx).region limit := by
  obtain ⟨hf, usable, hv, hs, hd⟩ := hp
  let part := @Sigma.mk _ (fun i => (seq i).prog.Coord) idx ⁻¹' usable
  let tight := (seq idx).block.system.active (projectPoint seq idx pt)
  let small := (seq idx).block.nullspace tight part
  let big := (combined seq).nullspace ((combined seq).system.active pt) usable
  refine ⟨fun row => hf ⟨idx, row⟩, part, hv idx, ?_, ?_⟩
  · intro row hr coord hc
    apply hs ⟨idx, row⟩ hr
    change Sigma.mk idx coord ∈ (combined seq).support ⟨idx, row⟩
    rw [support_combined]
    exact ⟨coord, hc, rfl⟩
  have hm : ∀ dir ∈ small, embed seq idx dir ∈ big := by
    intro dir hh
    constructor
    · rintro ⟨other, coord⟩ hn
      change project seq other (embed seq idx dir) coord = 0
      by_cases he : other = idx
      · subst other
        rw [project_embed]
        exact hh.1 coord hn
      · rw [project_embed_ne seq he]; rfl
    · apply (System.mem_directions _).mpr
      rintro ⟨other, row⟩ hr
      change (seq other).block.coeff row (project seq other (embed seq idx dir)) = 0
      by_cases he : other = idx
      · subst other
        rw [project_embed]
        exact (System.mem_directions _).mp hh.2 row hr
      · rw [project_embed_ne seq he, map_zero]
  have hi : Function.Injective ((embed seq idx).restrict hm) := by
    intro first last he
    apply Subtype.ext
    have hh := congrArg (fun v : big => project seq idx v.val) he
    simpa [project_embed] using hh
  exact (LinearMap.finrank_le_finrank_of_injective hi).trans hd

end Package
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Normalization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module

namespace OAI.Geometry.Hirsch.Blocking

variable {Coord Row Other : Type} (block : Blocking Coord Row)

def UnitWeights : Prop := ∀ row, block.coeff row 1 = 1

theorem UnitWeights.constant {block : Blocking Coord Row} (hu : block.UnitWeights)
    (row : Row) (value : ℝ) : block.coeff row (fun _ => value) = value := by
  rw [show (fun _ : Coord => value) = value • 1 by ext; simp, map_smul, hu row, smul_eq_mul, mul_one]

theorem UnitWeights.lower {block : Blocking Coord Row} (hu : block.UnitWeights)
    (row : Row) {vec : Vec Coord} {value : ℝ} (hh : ∀ idx, value ≤ vec idx) :
    value ≤ block.coeff row vec :=
  (hu.constant row value).symm.trans_le (block.monotone row hh)

theorem UnitWeights.individual {block : Blocking Coord Row} (hu : block.UnitWeights) (idx : Coord) :
    ∃ row, block.coeff row = LinearMap.proj idx := by
  obtain ⟨row, weight, _, he⟩ := block.individual idx
  have hh := hu row
  simp [he] at hh
  exact ⟨row, by simp [he, hh]⟩

def normalize : Blocking Coord Row where
  coeff row := (block.coeff row 1)⁻¹ • block.coeff row
  slope row := (block.coeff row 1)⁻¹ * block.slope row
  offset row := (block.coeff row 1)⁻¹ * block.offset row
  monotone row := fun _ _ hh => mul_le_mul_of_nonneg_left (block.monotone row hh)
    (inv_nonneg.mpr (block.positive row).le)
  positive row := mul_pos (inv_pos.mpr (block.positive row)) (block.positive row)
  individual idx := by
    obtain ⟨row, weight, hw, he⟩ := block.individual idx
    exact ⟨row, _, mul_pos (inv_pos.mpr (block.positive row)) hw, by rw [he, smul_smul]⟩

theorem unit_normalize : block.normalize.UnitWeights := fun row => inv_mul_cancel₀ (block.positive row).ne'

def slack (row : Row) (pt : Timed Coord) := block.coeff row pt.2 - (block.slope row * pt.1 + block.offset row)

theorem feasible (pt : Timed Coord) : pt ∈ block.system.body ↔ ∀ row, 0 ≤ block.slack row pt := by
  rw [← mem_slice]
  simp [System.body, slice, slack]

theorem tight (pt : Timed Coord) (row : Row) :
    row ∈ block.system.active pt ↔ block.slack row pt = 0 := by
  rw [← active_slice]
  simp [slice, System.active, slack, sub_eq_zero]

theorem slack_normalize (row : Row) (pt : Timed Coord) :
    block.normalize.slack row pt = (block.coeff row 1)⁻¹ * block.slack row pt := by
  simp only [slack, normalize, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem support_normalize (row : Row) : block.normalize.support row = block.support row := by
  ext idx
  simp [support, normalize, (block.positive row).ne']

theorem admissible_normalize (viable : Set Coord → Prop) (limit : ℕ) :
    block.normalize.admissible viable limit = block.admissible viable limit := by
  have ha : ∀ pt, block.normalize.system.active pt = block.system.active pt := by
    intro pt
    ext row
    simp [tight, slack_normalize, (block.positive row).ne']
  have hb : block.normalize.system.body = block.system.body := by
    ext pt
    simp only [feasible, slack_normalize, mul_nonneg_iff_of_pos_left (inv_pos.mpr (block.positive _))]
  have hk : ∀ rows, (block.normalize.slice 0).directions rows = (block.slice 0).directions rows := by
    intro rows
    ext dir
    simp [System.mem_directions, slice, normalize, (block.positive _).ne']
  have hr : ∀ pt usable, finrank ℝ (block.normalize.nullspace (block.normalize.system.active pt) usable) =
      finrank ℝ (block.nullspace (block.system.active pt) usable) := by
    intro pt usable
    rw [nullspace, hk, ha]
    rfl
  simp only [admissible, certified, hr, ha, hb, support_normalize]

theorem admissible_of_tight [Finite Coord] {other : Blocking Coord Other}
    {viable : Set Coord → Prop} {limit : ℕ} {src dst : Timed Coord}
    (hp : src ∈ other.admissible viable limit) (hf : dst ∈ block.system.body)
    (hw : block.coeff '' block.system.active dst = other.coeff '' other.system.active src) :
    dst ∈ block.admissible viable limit := by
  obtain ⟨_, usable, hv, hs, hd⟩ := hp
  refine ⟨hf, usable, hv, ?_, le_trans (Submodule.finrank_mono ?_) hd⟩
  · intro row hr
    obtain ⟨idx, hi, he⟩ := hw.subset (mem_image_of_mem _ hr)
    simpa [support, he] using hs idx hi
  · rintro dir ⟨hu, hh⟩
    refine ⟨hu, (System.mem_directions _).mpr (fun row hr => ?_)⟩
    obtain ⟨idx, hi, he⟩ := hw.symm.subset (mem_image_of_mem _ hr)
    change other.coeff row dir = 0
    rw [← he]
    exact (System.mem_directions _).mp hh idx hi

end OAI.Geometry.Hirsch.Blocking
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Readings
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

variable {Index : Type} [Fintype Index] [Nonempty Index]

def least (values : Index → ℝ) := Finset.univ.inf' Finset.univ_nonempty values

theorem least_le (values : Index → ℝ) (idx : Index) : least values ≤ values idx :=
  Finset.inf'_le values (Finset.mem_univ idx)

theorem le_least {values : Index → ℝ} {lower : ℝ} (hh : ∀ idx, lower ≤ values idx) :
    lower ≤ least values :=
  Finset.le_inf' _ _ (fun idx _ => hh idx)

theorem least_attained (values : Index → ℝ) : ∃ idx, least values = values idx := by
  obtain ⟨idx, _, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty values
  exact ⟨idx, he⟩

theorem continuous_least {Space : Type} [TopologicalSpace Space] {values : Index → Space → ℝ}
    (hc : ∀ idx, Continuous (values idx)) : Continuous (fun pt => least (fun idx => values idx pt)) :=
  Continuous.finset_inf'_apply _ (fun idx _ => hc idx)

theorem least_concave {first mid last : Index → ℝ}
    (hh : ∀ idx, (first idx + last idx) / 2 ≤ mid idx) :
    (least first + least last) / 2 ≤ least mid := by
  apply le_least
  intro idx
  linarith [hh idx, least_le first idx, least_le last idx]

def peak (values : Index → ℝ) := -least (-values)

theorem le_peak (values : Index → ℝ) (idx : Index) : values idx ≤ peak values := by
  simpa [peak] using neg_le_neg (least_le (-values) idx)

theorem peak_attained (values : Index → ℝ) : ∃ idx, peak values = values idx := by
  obtain ⟨idx, hh⟩ := least_attained (-values)
  exact ⟨idx, by simp [peak, hh]⟩

theorem continuous_peak {Space : Type} [TopologicalSpace Space] {values : Index → Space → ℝ}
    (hc : ∀ idx, Continuous (values idx)) : Continuous (fun pt => peak (fun idx => values idx pt)) :=
  (continuous_least fun idx => (hc idx).neg).neg

namespace Readings

structure Upper (Index : Type) where
  slope : Index → ℝ
  intercept : Index → ℝ
  small : ∀ idx, |slope idx| < 1 / 4

def Upper.line (upper : Upper Index) (time : ℝ) (idx : Index) :=
  upper.intercept idx - upper.slope idx * time

def Upper.bound (upper : Upper Index) (time : ℝ) := least (upper.line time)

variable {Left Right : Type} [Fintype Left] [Nonempty Left] [Fintype Right] [Nonempty Right]
  (early : Upper Left) (late : Upper Right)

def root (left : Left) (right : Right) :=
  (early.intercept left - late.intercept right) / (1 + early.slope left - late.slope right)

def clock := least fun left => peak (root early late left)

omit [Fintype Left] [Nonempty Left] [Fintype Right] [Nonempty Right] in
theorem denom_pos (left : Left) (right : Right) : 0 < 1 + early.slope left - late.slope right := by
  linarith [(abs_lt.mp (early.small left)).1, (abs_lt.mp (late.small right)).2]

omit [Fintype Left] [Nonempty Left] [Fintype Right] [Nonempty Right] in
theorem le_root (time : ℝ) (left : Left) (right : Right) :
    time ≤ root early late left right ↔ time ≤ early.line time left - late.line time right := by
  rw [root, le_div_iff₀ (denom_pos early late left right)]
  unfold Upper.line
  constructor <;> intro hh <;> linarith

omit [Fintype Left] [Nonempty Left] [Fintype Right] [Nonempty Right] in
theorem root_le (time : ℝ) (left : Left) (right : Right) :
    root early late left right ≤ time ↔ early.line time left - late.line time right ≤ time := by
  rw [root, div_le_iff₀ (denom_pos early late left right)]
  unfold Upper.line
  constructor <;> intro hh <;> linarith

theorem le_clock (time : ℝ) :
    time ≤ clock early late ↔ time ≤ early.bound time - late.bound time := by
  unfold clock Upper.bound
  constructor
  · intro hh
    obtain ⟨left, hl⟩ := least_attained (early.line time)
    obtain ⟨right, hr⟩ := peak_attained (root early late left)
    have he := (le_root early late time left right).mp
      ((hh.trans (least_le _ left)).trans_eq hr)
    linarith [least_le (late.line time) right]
  · intro hh
    obtain ⟨right, hr⟩ := least_attained (late.line time)
    refine le_least fun left => le_trans ?_ (le_peak _ right)
    apply (le_root early late time left right).mpr
    linarith [least_le (early.line time) left]

theorem clock_le (time : ℝ) :
    clock early late ≤ time ↔ early.bound time - late.bound time ≤ time := by
  unfold clock Upper.bound
  constructor
  · intro hh
    obtain ⟨left, hl⟩ := least_attained (fun left => peak (root early late left))
    obtain ⟨right, hr⟩ := least_attained (late.line time)
    rw [hl] at hh
    have he := (root_le early late time left right).mp ((le_peak _ right).trans hh)
    linarith [least_le (early.line time) left]
  · intro hh
    obtain ⟨left, hl⟩ := least_attained (early.line time)
    obtain ⟨right, hr⟩ := peak_attained (root early late left)
    apply (least_le _ left).trans
    rw [hr]
    apply (root_le early late time left right).mpr
    linarith [least_le (late.line time) right]

theorem fixed_point (time : ℝ) :
    time = clock early late ↔ time = early.bound time - late.bound time := by
  simp only [le_antisymm_iff, le_clock, clock_le]

theorem bounded {cap : ℝ} (hc : 0 ≤ cap)
    (he : ∀ time ∈ Icc (-cap) cap, early.bound time ∈ Icc 0 cap)
    (hl : ∀ time ∈ Icc (-cap) cap, late.bound time ∈ Icc 0 cap) :
    clock early late ∈ Icc (-cap) cap := by
  have hh : -cap ≤ cap := by linarith
  refine ⟨(le_clock ..).mpr ?_, (clock_le ..).mpr ?_⟩
  · linarith [(he _ ⟨le_rfl, hh⟩).1, (hl _ ⟨le_rfl, hh⟩).2]
  · linarith [(he _ ⟨hh, le_rfl⟩).2, (hl _ ⟨hh, le_rfl⟩).1]

theorem continuous_clock {Space : Type} [TopologicalSpace Space]
    {early : Space → Upper Left} {late : Space → Upper Right}
    (he : ∀ idx, Continuous (fun pt => (early pt).intercept idx))
    (hl : ∀ idx, Continuous (fun pt => (late pt).intercept idx))
    (he' : ∀ idx, Continuous (fun pt => (early pt).slope idx))
    (hl' : ∀ idx, Continuous (fun pt => (late pt).slope idx)) :
    Continuous (fun pt => clock (early pt) (late pt)) := by
  apply continuous_least
  intro left
  apply continuous_peak
  intro right
  exact ((he left).sub (hl right)).div ((continuous_const.add (he' left)).sub (hl' right))
    (fun pt => (denom_pos _ _ _ _).ne')

def weight (early late res : ℝ) := (1 - res - 2 * late) / (1 + early - late)

theorem weights {early late res : ℝ} (he : |early| < 1/4) (hl : |late| < 1/4) (hr : |res| < 1/4) :
    0 < weight early late res ∧ weight early late res < 2 ∧
    weight early late res * (1 + early - late) = 1 - res - 2 * late := by
  rw [abs_lt] at he hl hr
  have hh : 0 < 1 + early - late := by linarith
  exact ⟨div_pos (by linarith) hh, (div_lt_iff₀ hh).mpr (by linarith), div_mul_cancel₀ _ hh.ne'⟩

theorem eliminate {early late res : ℝ} (he : |early| < 1/4) (hl : |late| < 1/4)
    (hr : |res| < 1/4) (first last resource s u : ℝ) :
    let factor := weight early late res
    factor * first + (2 - factor) * last + resource =
      factor * (first - early * (s - u) - s) + (2 - factor) * (last - late * (s - u) - u) +
        (resource - res * (s - u) + s + u) := by
  dsimp only
  linear_combination (s - u) * (weights he hl hr).2.2

end Readings
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Overlay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

structure Placement (Index : Type) where
  speed : ℝ
  positive : 0 < speed
  center : Index → ℝ
  separated : ∀ {first last}, first ≠ last → 4 ≤ |center first - center last|

namespace Placement

variable {Index Coord Row : Type} (place : Placement Index)

def axis (time : ℝ) := place.speed * (time - 1/4)
def localTime (idx : Index) (time : ℝ) := 2 * (place.axis time - place.center idx) + 1/2
def window (idx : Index) := {time | |place.axis time - place.center idx| ≤ 1/4}
def influence (idx : Index) := {time | |place.axis time - place.center idx| < 1}
def gap (idx : Index) (side : Bool) := place.center idx + if side then 1 else -1
def tangent (site time : ℝ) := 2 * site * place.axis time - site ^ 2

theorem dominates {idx : Index} {site time : ℝ} (ht : time ∈ place.window idx)
    (hs : 1 ≤ |place.center idx - site|) :
    place.tangent site time + 1/2 ≤ place.tangent (place.center idx) time := by
  change |place.axis time - place.center idx| ≤ 1/4 at ht
  rw [abs_le] at ht
  unfold tangent
  rcases le_abs.mp hs with hh | hh <;> nlinarith

theorem gap_separated (idx other : Index) (side : Bool) :
    1 ≤ |place.center idx - place.gap other side| := by
  by_cases he : idx = other
  · subst other
    cases side <;> simp [gap]
  have hs := place.separated he
  cases side <;> simp only [gap, Bool.false_eq_true, ↓reduceIte] <;> grind

variable (block : Blocking Coord Row)

def raw (idx : Index) (row : Row) (time : ℝ) :=
  block.slope row * place.localTime idx time + block.offset row

def Bounded (cap bound : ℝ) : Prop :=
  ∀ idx row time, |time| ≤ cap → |place.raw block idx row time| ≤ bound

theorem bounded [Finite Index] [Finite Row] (cap : ℝ) :
    ∃ bound, 0 < bound ∧ place.Bounded block cap bound := by
  have hh : ∀ pair : Index × Row, ∃ val, ∀ time ∈ Icc (-cap) cap,
      |place.raw block pair.1 pair.2 time| ≤ val := by
    intro pair
    have hc : Continuous (fun time => |place.raw block pair.1 pair.2 time|) := by
      unfold raw localTime axis
      fun_prop
    obtain ⟨val, hv⟩ := (isCompact_Icc.image hc).bddAbove
    exact ⟨val, fun _ ht => hv (mem_image_of_mem _ ht)⟩
  choose val hv using hh
  obtain ⟨bound, hb⟩ := Finite.bddAbove_range val
  exact ⟨max 1 bound, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun idx row time ht =>
    ((hv (idx, row) time (abs_le.mp ht)).trans (hb (mem_range_self _))).trans (le_max_right _ _)⟩

abbrev Rows (Index Coord Row : Type) := (Index × Row) ⊕ (Index × Bool × Coord)

def height (bound : ℝ) (row : Rows Index Coord Row) (time : ℝ) : ℝ :=
  match row with
  | .inl (idx, src) => place.raw block idx src time + 8 * bound * place.tangent (place.center idx) time
  | .inr (idx, side, _) => 8 * bound * place.tangent (place.gap idx side) time

theorem affine (bound : ℝ) (row : Rows Index Coord Row) (time : ℝ) :
    (place.height block bound row 1 - place.height block bound row 0) * time +
      place.height block bound row 0 = place.height block bound row time := by
  rcases row with ⟨idx, src⟩ | ⟨idx, side, coord⟩ <;>
    simp only [height, raw, localTime, tangent, axis] <;> ring

variable [Nonempty Index]

def overlay (bound : ℝ) : Blocking Coord (Rows Index Coord Row) where
  coeff
    | .inl pair => block.coeff pair.2
    | .inr triple => LinearMap.proj triple.2.2
  slope row := place.height block bound row 1 - place.height block bound row 0
  offset row := place.height block bound row 0
  monotone := by
    rintro (pair | triple)
    · exact block.monotone _
    · exact fun _ _ hh => hh _
  positive := by
    rintro (pair | triple)
    · exact block.positive _
    · exact zero_lt_one
  individual idx := ⟨.inr (Classical.arbitrary _, false, idx), 1, one_pos, (one_smul _ _).symm⟩

def shift (bound : ℝ) (idx : Index) (time : ℝ) :=
  8 * bound * place.tangent (place.center idx) time

def decode (bound : ℝ) (idx : Index) (pt : Timed Coord) : Timed Coord :=
  (place.localTime idx pt.1, pt.2 - fun _ => place.shift bound idx pt.1)

theorem copy_slack (hu : block.UnitWeights) (bound : ℝ) (idx : Index) (row : Row) (pt : Timed Coord) :
    (place.overlay block bound).slack (.inl (idx, row)) pt = block.slack row (place.decode bound idx pt) := by
  simp only [Blocking.slack, overlay, affine, decode, map_sub, hu.constant]
  unfold height raw shift
  ring

theorem blank_slack (bound : ℝ) (idx : Index) (side : Bool) (coord : Coord) (pt : Timed Coord) :
    (place.overlay block bound).slack (.inr (idx, side, coord)) pt =
      pt.2 coord - 8 * bound * place.tangent (place.gap idx side) pt.1 := by
  simp only [Blocking.slack, overlay, affine, LinearMap.proj_apply]
  rfl

variable {bound cap : ℝ} {pt : Timed Coord} {idx : Index}

theorem decode_feasible (hu : block.UnitWeights) (hp : pt ∈ (place.overlay block bound).system.body) :
    place.decode bound idx pt ∈ block.system.body := by
  apply (block.feasible _).mpr
  intro row
  rw [← place.copy_slack block hu]
  exact ((place.overlay block bound).feasible _).mp hp _

theorem strict_other (hu : block.UnitWeights) (hb : 0 < bound) (hm : place.Bounded block cap bound)
    (ht : |pt.1| ≤ cap) (hw : pt.1 ∈ place.window idx)
    (hp : place.decode bound idx pt ∈ block.system.body) (row : Rows Index Coord Row)
    (hn : ∀ src, row ≠ .inl (idx, src)) : 0 < (place.overlay block bound).slack row pt := by
  have hl : ∀ coord, place.shift bound idx pt.1 - bound ≤ pt.2 coord := by
    intro coord
    obtain ⟨src, he⟩ := hu.individual coord
    have hh := (block.feasible _).mp hp src
    rw [Blocking.slack, he] at hh
    change 0 ≤ pt.2 coord - place.shift bound idx pt.1 - place.raw block idx src pt.1 at hh
    linarith [(abs_le.mp (hm idx src _ ht)).1]
  have hd : ∀ site, 1 ≤ |place.center idx - site| →
      8 * bound * place.tangent site pt.1 + 4 * bound ≤ place.shift bound idx pt.1 := by
    intro site hs
    unfold shift
    linarith [mul_le_mul_of_nonneg_left (place.dominates hw hs) (by positivity : 0 ≤ 8 * bound)]
  rcases row with ⟨other, src⟩ | ⟨other, side, coord⟩
  · have he : idx ≠ other := by rintro rfl; exact hn src rfl
    have hh := hd _ (le_trans (by norm_num) (place.separated he))
    simp only [Blocking.slack, overlay, affine]
    change 0 < block.coeff src pt.2 - (place.raw block other src pt.1 +
      8 * bound * place.tangent (place.center other) pt.1)
    linarith [hu.lower src hl, (abs_le.mp (hm other src _ ht)).2]
  · rw [blank_slack]
    linarith [hd _ (place.gap_separated idx other side), hl coord]

theorem decode_admissible [Finite Coord] (hu : block.UnitWeights) (hb : 0 < bound)
    (hm : place.Bounded block cap bound) (ht : |pt.1| ≤ cap) (hw : pt.1 ∈ place.window idx)
    {viable : Set Coord → Prop} {limit : ℕ}
    (hp : pt ∈ (place.overlay block bound).admissible viable limit) :
    place.decode bound idx pt ∈ block.admissible viable limit := by
  have hf := place.decode_feasible block hu (idx := idx) hp.1
  apply block.admissible_of_tight hp hf
  ext normal
  constructor
  · rintro ⟨src, hs, rfl⟩
    refine ⟨.inl (idx, src), ?_, rfl⟩
    rwa [Blocking.tight, copy_slack _ _ hu, ← Blocking.tight]
  · rintro ⟨row, hr, rfl⟩
    have hex : ∃ src, row = .inl (idx, src) := by
      by_contra! hn
      exact (place.strict_other block hu hb hm ht hw hf row hn).ne' (((place.overlay block bound).tight _ _).mp hr)
    obtain ⟨src, rfl⟩ := hex
    refine ⟨src, ?_, rfl⟩
    rwa [Blocking.tight, copy_slack _ _ hu, ← Blocking.tight] at hr

end Placement
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Clock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

variable {Coord Row : Type}

structure Tuned (block : Blocking Coord Row) (cap rho : ℝ) : Prop where
  unit : block.UnitWeights
  positive : 0 < rho
  slope : ∀ row, |rho * block.slope row| < 1/4
  rhs : ∀ row time, |time| ≤ cap → |rho * (block.slice time).rhs row| ≤ 1/32

namespace Tuned

variable {block : Blocking Coord Row} {cap rho : ℝ} (tune : Tuned block cap rho)

def upper (vec : Vec Coord) : Readings.Upper (Option Row) where
  slope row := row.elim 0 (fun src => rho * block.slope src)
  intercept row := row.elim cap (fun src => block.coeff src vec - rho * block.offset src)
  small := by rintro (_ | row); exacts [by norm_num, tune.slope row]

theorem line_some (vec : Vec Coord) (time : ℝ) (row : Row) :
    (tune.upper vec).line time (some row) = block.coeff row vec - rho * (block.slice time).rhs row := by
  simp [Readings.Upper.line, upper, Blocking.slice]
  ring

@[simp] theorem line_none (vec : Vec Coord) (time : ℝ) :
    (tune.upper vec).line time none = cap := by simp [Readings.Upper.line, upper]

def image (vec : Vec Coord) (time reading : ℝ) : Timed Coord :=
  (time, rho⁻¹ • (vec - fun _ => reading))

theorem slack (vec : Vec Coord) (time reading : ℝ) (row : Row) :
    rho * block.slack row (image (rho := rho) vec time reading) =
      (tune.upper vec).line time (some row) - reading := by
  rw [line_some]
  simp only [Blocking.slack, image, map_smul, map_sub, tune.unit.constant, smul_eq_mul, Blocking.slice]
  field_simp [tune.positive.ne']
  ring

variable [Fintype Row]

theorem lower {vec : Vec Coord} {time floor : ℝ} (ht : |time| ≤ cap)
    (hf : ∀ idx, floor ≤ vec idx) (hc : floor ≤ cap) :
    floor - 1/32 ≤ (tune.upper vec).bound time := by
  apply le_least
  rintro (_ | row)
  · rw [line_none]; linarith
  · rw [line_some]
    linarith [tune.unit.lower row hf, (abs_le.mp (tune.rhs row time ht)).2]

theorem upper_of_attained {vec : Vec Coord} {time floor : ℝ} (ht : |time| ≤ cap)
    (hf : ∃ idx, vec idx = floor) : (tune.upper vec).bound time ≤ floor + 1/32 := by
  obtain ⟨idx, hi⟩ := hf
  obtain ⟨row, hr⟩ := tune.unit.individual idx
  apply (least_le _ (some row)).trans
  rw [line_some, hr, LinearMap.proj_apply, hi]
  linarith [(abs_le.mp (tune.rhs row time ht)).1]

theorem bound_mem {vec : Vec Coord} (hf : ∀ idx, 1 ≤ vec idx) (hc : 1 ≤ cap) :
    ∀ time ∈ Icc (-cap) cap, (tune.upper vec).bound time ∈ Icc 0 cap := by
  intro time ht
  exact ⟨(by norm_num : (0 : ℝ) ≤ 1 - 1/32).trans (tune.lower (abs_le.mpr ht) hf hc),
    (least_le _ none).trans_eq (tune.line_none vec time)⟩

theorem image_feasible (vec : Vec Coord) (time : ℝ) :
    image (rho := rho) vec time ((tune.upper vec).bound time) ∈ block.system.body := by
  apply (block.feasible _).mpr
  intro row
  apply (mul_nonneg_iff_of_pos_left tune.positive).mp
  rw [tune.slack]
  exact sub_nonneg.mpr (least_le _ _)

end Tuned

structure Coupler (Coord Row Resource ResRow : Type) where
  clock : Bool → Blocking Coord Row
  res : Blocking Resource ResRow
  cap : ℝ
  cap_ge : 1 ≤ cap
  rho : ℝ
  clockTune : ∀ side, Tuned (clock side) cap rho
  resTune : Tuned res cap rho

namespace Coupler

variable {Resource ResRow : Type} [Fintype Row] (cp : Coupler Coord Row Resource ResRow)

abbrev Clocks (Coord : Type) := Bool → Vec Coord

def upper (vec : Clocks Coord) (side : Bool) := (cp.clockTune side).upper (vec side)

def time (vec : Clocks Coord) := Readings.clock (cp.upper vec false) (cp.upper vec true)

def read (vec : Clocks Coord) (side : Bool) := (cp.upper vec side).bound (cp.time vec)

theorem time_eq (vec : Clocks Coord) : cp.time vec = cp.read vec false - cp.read vec true :=
  (Readings.fixed_point _ _ _).mp rfl

theorem continuous_time [Fintype Coord] : Continuous cp.time := by
  have hi : ∀ side row, Continuous (fun vec => (cp.upper vec side).intercept row) := by
    rintro side (_ | row)
    · exact continuous_const
    · exact (((cp.clock side).coeff row).continuous_of_finiteDimensional.comp
        (continuous_apply side)).sub continuous_const
  exact Readings.continuous_clock (hi false) (hi true)
    (fun _ => continuous_const) (fun _ => continuous_const)

theorem time_bound {vec : Clocks Coord} (hf : ∀ side idx, 1 ≤ vec side idx) :
    |cp.time vec| ≤ cp.cap :=
  abs_le.mpr (Readings.bounded _ _ (zero_le_one.trans cp.cap_ge)
    ((cp.clockTune false).bound_mem (hf false) cp.cap_ge)
    ((cp.clockTune true).bound_mem (hf true) cp.cap_ge))

def clockPt (vec : Clocks Coord) (side : Bool) :=
  Tuned.image (rho := cp.rho) (vec side) (cp.time vec) (cp.read vec side)

def resPt (vec : Clocks Coord) (slacks : Vec Resource) : Timed Resource :=
  Tuned.image (rho := cp.rho) slacks (cp.time vec) (-(cp.read vec false + cp.read vec true))

def upperSlack (vec : Clocks Coord) (side : Bool) (row : Option Row) :=
  (cp.upper vec side).line (cp.time vec) row - cp.read vec side

theorem upper_nonneg (vec : Clocks Coord) (side : Bool) (row : Option Row) :
    0 ≤ cp.upperSlack vec side row := sub_nonneg.mpr (least_le _ _)

theorem upper_attained (vec : Clocks Coord) (side : Bool) :
    ∃ row, cp.upperSlack vec side row = 0 := by
  obtain ⟨row, hr⟩ := least_attained ((cp.upper vec side).line (cp.time vec))
  exact ⟨row, sub_eq_zero.mpr hr.symm⟩

theorem clock_tight (vec : Clocks Coord) (side : Bool) (row : Row) :
    cp.upperSlack vec side (some row) = 0 ↔ row ∈ (cp.clock side).system.active (cp.clockPt vec side) := by
  rw [Blocking.tight, upperSlack, upper, ← Tuned.slack, mul_eq_zero]
  simp [cp.resTune.positive.ne', clockPt]

end Coupler
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Completion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.System

variable {Space Row : Type} [AddCommGroup Space] [Module ℝ Space] [Finite Row]
  {sys : System Space Row} {pt dir : Space}

theorem first_contact (hp : pt ∈ sys.body) (hn : ∃ row, sys.normal row dir < 0) :
    ∃ scale : ℝ, 0 ≤ scale ∧ pt + scale • dir ∈ sys.body ∧
      ∃ row ∈ sys.active (pt + scale • dir), sys.normal row dir < 0 := by
  let falling := {row | sys.normal row dir < 0}
  let ratio := fun row => (sys.normal row pt - sys.rhs row) / (-sys.normal row dir)
  obtain ⟨pivot, hf, hmin⟩ := exists_min_image falling ratio (toFinite _) hn
  have hh : 0 < -sys.normal pivot dir := neg_pos.mpr hf
  have hr : 0 ≤ ratio pivot := div_nonneg (sub_nonneg.mpr (hp pivot)) hh.le
  refine ⟨ratio pivot, hr, ?_, pivot, ?_, hf⟩
  · intro row
    rw [map_add, map_smul, smul_eq_mul]
    by_cases hl : sys.normal row dir < 0
    · have he := (le_div_iff₀ (neg_pos.mpr hl)).mp (hmin row hl)
      linarith
    · linarith [hp row, mul_nonneg hr (le_of_not_gt hl)]
  · change sys.normal pivot _ = _
    rw [map_add, map_smul, smul_eq_mul]
    have he : ratio pivot * (-sys.normal pivot dir) = _ := div_mul_cancel₀ _ hh.ne'
    linarith

theorem complete_vertex (pointed : sys.directions univ = ⊥) (hp : pt ∈ sys.body) :
    ∃ best ∈ sys.body.extremePoints ℝ, sys.active pt ⊆ sys.active best := by
  let candidates := sys.active '' sys.locus (sys.active pt)
  have hne : candidates.Nonempty := ⟨_, pt, ⟨hp, Subset.rfl⟩, rfl⟩
  obtain ⟨_, ⟨best, hb, rfl⟩, hmax⟩ := exists_max_image candidates Set.ncard (toFinite _) hne
  refine ⟨best, (vertex_iff hb.1).mpr ?_, hb.2⟩
  by_contra hn
  obtain ⟨dir, hd, hd'⟩ := (Submodule.ne_bot_iff _).mp hn
  have hex : ∃ row, sys.normal row dir ≠ 0 := by
    by_contra! hh
    have hz := sys.mem_directions.mpr (show ∀ row ∈ univ, sys.normal row dir = 0 from fun row _ => hh row)
    rw [pointed] at hz
    exact hd' hz
  obtain ⟨row, hr⟩ := hex
  have hf : ∃ shift ∈ sys.directions (sys.active best), sys.normal row shift < 0 := by
    rcases lt_or_gt_of_ne hr with hh | hh
    · exact ⟨dir, hd, hh⟩
    · exact ⟨-dir, Submodule.neg_mem _ hd, by simpa using hh⟩
  obtain ⟨shift, hshift, hf⟩ := hf
  obtain ⟨scale, _, hm, pivot, ht, hl⟩ := first_contact hb.1 ⟨row, hf⟩
  have hs : sys.active best ⊆ sys.active (best + scale • shift) := by
    intro idx hi
    change sys.normal idx _ = _
    rw [map_add, map_smul, sys.mem_directions.mp hshift idx hi, smul_zero, add_zero]
    exact hi
  have hlt : sys.active best ⊂ sys.active (best + scale • shift) :=
    ssubset_iff_subset_ne.mpr ⟨hs, fun he => hl.ne (sys.mem_directions.mp hshift pivot (he.symm ▸ ht))⟩
  exact (ncard_lt_ncard hlt).not_ge (hmax _ ⟨_, ⟨hm, hb.2.trans hs⟩, rfl⟩)

end OAI.Geometry.Hirsch.System
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Restriction
attribute [-simp] _root_.OAI.Geometry.Hirsch.Tuned.line_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module

namespace OAI.Geometry.Hirsch

variable {Coord Row : Type}

def mask (usable : Set Coord) (vec : Vec Coord) : supported usable := by
  classical
  exact ⟨fun idx => if idx ∈ usable then vec idx else 0, fun idx hh => by simp [hh]⟩

namespace Blocking

variable (block : Blocking Coord Row)

def weight (row : Row) (idx : Coord) : ℝ := by
  classical
  exact block.coeff row (Pi.single idx 1)

theorem weight_nonneg (row : Row) (idx : Coord) : 0 ≤ block.weight row idx := by
  classical
  unfold weight
  rw [← map_zero (block.coeff row)]
  apply block.monotone
  intro other
  simp [Pi.single_apply]; split <;> norm_num

theorem weight_pos {row : Row} {idx : Coord} (hi : idx ∈ block.support row) :
    0 < block.weight row idx := lt_of_le_of_ne (block.weight_nonneg row idx) (Ne.symm hi)

theorem support_proj {row : Row} {idx : Coord} {scale : ℝ} (hs : scale ≠ 0)
    (he : block.coeff row = scale • LinearMap.proj idx) : block.support row = {idx} := by
  classical
  ext other
  simp [support, he, hs, Pi.single_apply, eq_comm]

variable [Fintype Coord]

theorem expand (row : Row) (vec : Vec Coord) :
    block.coeff row vec = ∑ idx, block.weight row idx * vec idx := by
  classical
  nth_rw 1 [← Finset.univ_sum_single vec]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro idx _
  rw [show Pi.single idx (vec idx) = vec idx • (Pi.single idx 1 : Vec Coord) by
    rw [← Pi.single_smul]; simp, map_smul, smul_eq_mul, mul_comm]
  rfl

theorem local_eq (row : Row) {first last : Vec Coord} (hh : EqOn first last (block.support row)) :
    block.coeff row first = block.coeff row last := by
  rw [block.expand row first, block.expand row last]
  apply Finset.sum_congr rfl
  intro idx _
  by_cases hi : idx ∈ block.support row
  · rw [hh hi]
  · have he : block.weight row idx = 0 := not_ne_iff.mp hi
    rw [he, zero_mul, zero_mul]

theorem coeff_mask (row : Row) (vec : Vec Coord) {usable : Set Coord}
    (hh : block.support row ⊆ usable) : block.coeff row (mask usable vec).val = block.coeff row vec := by
  apply block.local_eq
  intro idx hi
  simp [mask, hh hi]

def retained (usable : Set Coord) : Set Row := {row | block.support row ⊆ usable}

def restriction (usable : Set Coord) (rhs : Row → ℝ) :
    System (supported usable) (block.retained usable) where
  normal row := (block.coeff row).domRestrict (supported usable)
  rhs row := rhs row

omit [Fintype Coord] in
theorem pointed (usable : Set Coord) (rhs : Row → ℝ) :
    (block.restriction usable rhs).directions univ = ⊥ := by
  apply le_bot_iff.mp
  intro dir hd
  change dir = 0
  ext idx
  by_cases hi : idx ∈ usable
  · obtain ⟨row, scale, hs, he⟩ := block.individual idx
    have hr : row ∈ block.retained usable := by
      change block.support row ⊆ usable
      rw [block.support_proj hs.ne' he]
      exact singleton_subset_iff.mpr hi
    have hz := (System.mem_directions _).mp hd ⟨row, hr⟩ (mem_univ _)
    change block.coeff row dir.val = 0 at hz
    rw [he] at hz
    exact (mul_eq_zero.mp hz).resolve_left hs.ne'
  · exact dir.property idx hi

theorem perturb_restriction {pt : Timed Coord} {tol : ℝ} (ht : 0 < tol)
    (usable : Set Coord) (selected : Set Row)
    (hf : ∀ row, -tol < block.slack row pt)
    (hs : ∀ row ∈ selected, block.slack row pt < tol) :
    ∃ rhs, (∀ row, |rhs row - (block.slice pt.1).rhs row| < tol) ∧
      mask usable pt.2 ∈ (block.restriction usable rhs).body ∧
      ∀ row : block.retained usable, row.val ∈ selected →
        row ∈ (block.restriction usable rhs).active (mask usable pt.2) := by
  classical
  let rhs := fun row => if row ∈ selected ∨ block.slack row pt < 0
    then block.coeff row pt.2 else (block.slice pt.1).rhs row
  refine ⟨rhs, ?_, ?_, ?_⟩
  · intro row
    unfold rhs
    split
    · rename_i hh
      exact abs_lt.mpr ⟨hf row, hh.elim (hs row) (fun hn => hn.trans ht)⟩
    · simpa using ht
  · intro row
    change rhs row.val ≤ block.coeff row.val (mask usable pt.2).val
    rw [block.coeff_mask _ _ row.property]
    unfold rhs
    split
    · exact le_rfl
    · rename_i hh
      exact sub_nonneg.mp (le_of_not_gt (fun hn => hh (Or.inr hn)))
  · intro row hr
    change block.coeff row.val (mask usable pt.2).val = rhs row.val
    rw [block.coeff_mask _ _ row.property]
    simp [rhs, hr]

end Blocking
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Elimination
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

variable {Coord Row Resource ResRow : Type}

abbrev Triple (Row ResRow : Type) := Option Row × Option Row × ResRow

def Triple.side (triple : Triple Row ResRow) (side : Bool) := if side then triple.2.1 else triple.1

namespace Coupler

variable (cp : Coupler Coord Row Resource ResRow) (triple : Triple Row ResRow)

def slope (side : Bool) := (cp.upper 0 side).slope (triple.side side)

def factor := Readings.weight (cp.slope triple false) (cp.slope triple true)
  (cp.rho * cp.res.slope triple.2.2)

def multiplier (side : Bool) := if side then 2 - cp.factor triple else cp.factor triple

theorem mult_pos (side : Bool) : 0 < cp.multiplier triple side := by
  have hh := Readings.weights ((cp.upper 0 false).small triple.1) ((cp.upper 0 true).small triple.2.1)
    (cp.resTune.slope triple.2.2)
  cases side
  · exact hh.1
  · exact sub_pos.mpr hh.2.1

def intercept (vec : Clocks Coord) (side : Bool) :=
  (cp.upper vec side).intercept (triple.side side)

def combined (vec : Clocks Coord) (slacks : Vec Resource) :=
  cp.multiplier triple false * cp.intercept triple vec false +
  cp.multiplier triple true * cp.intercept triple vec true +
    cp.res.coeff triple.2.2 slacks - cp.rho * cp.res.offset triple.2.2

variable [Fintype Row]

theorem upper_eq (vec : Clocks Coord) (side : Bool) :
    cp.upperSlack vec side (triple.side side) =
      cp.intercept triple vec side - cp.slope triple side * cp.time vec - cp.read vec side := rfl

theorem expansion (vec : Clocks Coord) (slacks : Vec Resource) :
    cp.combined triple vec slacks =
      cp.multiplier triple false * cp.upperSlack vec false (triple.side false) +
      cp.multiplier triple true * cp.upperSlack vec true (triple.side true) +
      cp.rho * cp.res.slack triple.2.2 (cp.resPt vec slacks) := by
  have hh := Readings.eliminate ((cp.upper 0 false).small (triple.side false))
    ((cp.upper 0 true).small (triple.side true)) (cp.resTune.slope triple.2.2)
    (cp.intercept triple vec false) (cp.intercept triple vec true)
    (cp.res.coeff triple.2.2 slacks - cp.rho * cp.res.offset triple.2.2)
    (cp.read vec false) (cp.read vec true)
  rw [upper_eq, upper_eq, resPt, cp.resTune.slack, Tuned.line_some, cp.time_eq]
  unfold combined multiplier factor slope
  simp only [Bool.false_eq_true, ↓reduceIte, Blocking.slice]
  linear_combination hh

def Active (vec : Clocks Coord) (slacks : Vec Resource) : Prop :=
  (∀ side, cp.upperSlack vec side (triple.side side) = 0) ∧
    triple.2.2 ∈ cp.res.system.active (cp.resPt vec slacks)

theorem nonneg {vec : Clocks Coord} {slacks : Vec Resource}
    (hf : cp.resPt vec slacks ∈ cp.res.system.body) : 0 ≤ cp.combined triple vec slacks := by
  rw [cp.expansion]
  exact add_nonneg (add_nonneg (mul_nonneg (cp.mult_pos _ _).le (cp.upper_nonneg ..))
    (mul_nonneg (cp.mult_pos _ _).le (cp.upper_nonneg ..)))
    (mul_nonneg cp.resTune.positive.le ((cp.res.feasible _).mp hf _))

theorem zero_iff {vec : Clocks Coord} {slacks : Vec Resource}
    (hf : cp.resPt vec slacks ∈ cp.res.system.body) :
    cp.combined triple vec slacks = 0 ↔ cp.Active triple vec slacks := by
  have hh := fun side => mul_nonneg (cp.mult_pos triple side).le (cp.upper_nonneg vec side (triple.side side))
  have hr := mul_nonneg cp.resTune.positive.le ((cp.res.feasible _).mp hf triple.2.2)
  rw [expansion, add_eq_zero_iff_of_nonneg (add_nonneg (hh false) (hh true)) hr,
    add_eq_zero_iff_of_nonneg (hh false) (hh true)]
  simp [Active, Bool.forall_bool, Blocking.tight, (cp.mult_pos triple _).ne', cp.resTune.positive.ne']

theorem feasible_of_combined {vec : Clocks Coord} {slacks : Vec Resource}
    (hh : ∀ triple, 0 ≤ cp.combined triple vec slacks) : cp.resPt vec slacks ∈ cp.res.system.body := by
  obtain ⟨left, hl⟩ := cp.upper_attained vec false
  obtain ⟨right, hr⟩ := cp.upper_attained vec true
  apply (cp.res.feasible _).mpr
  intro row
  have hv := hh (left, right, row)
  rw [expansion] at hv
  simpa [Triple.side, hl, hr, mul_nonneg_iff_of_pos_left cp.resTune.positive] using hv

theorem active_of_resource {vec : Clocks Coord} {slacks : Vec Resource} {row : ResRow}
    (hr : row ∈ cp.res.system.active (cp.resPt vec slacks)) :
    ∃ triple, cp.Active triple vec slacks ∧ triple.2.2 = row := by
  obtain ⟨left, hl⟩ := cp.upper_attained vec false
  obtain ⟨right, hh⟩ := cp.upper_attained vec true
  exact ⟨(left, right, row), ⟨by rintro (_ | _) <;> assumption, hr⟩, rfl⟩

theorem active_of_clock {vec : Clocks Coord} {slacks : Vec Resource} {side : Bool} {row : Row}
    (ha : ∃ triple, cp.Active triple vec slacks)
    (hr : row ∈ (cp.clock side).system.active (cp.clockPt vec side)) :
    ∃ triple, cp.Active triple vec slacks ∧ triple.side side = some row := by
  obtain ⟨tr, hh, hres⟩ := ha
  have ht := (cp.clock_tight vec side row).mpr hr
  cases side
  · exact ⟨(some row, tr.2), ⟨by rintro (_ | _); exacts [ht, hh true], hres⟩, rfl⟩
  · exact ⟨(tr.1, some row, tr.2.2), ⟨by rintro (_ | _); exacts [hh false, ht], hres⟩, rfl⟩

theorem affine_read {first mid last : Clocks Coord}
    (hav : mid = (1/2 : ℝ) • (first + last))
    (hf : ∀ side, cp.upperSlack first side (triple.side side) = 0)
    (hm : ∀ side, cp.upperSlack mid side (triple.side side) = 0)
    (hl : ∀ side, cp.upperSlack last side (triple.side side) = 0) :
    cp.time mid = (cp.time first + cp.time last) / 2 ∧
      ∀ side, cp.read mid side = (cp.read first side + cp.read last side) / 2 := by
  have hint : ∀ side, 2 * cp.intercept triple mid side =
      cp.intercept triple first side + cp.intercept triple last side := by
    intro side
    unfold intercept upper Tuned.upper
    dsimp only
    cases triple.side side <;> simp [hav, map_smul, map_add] <;> ring
  simp only [upper_eq] at hf hm hl
  have diff : ∀ side, 2 * cp.read mid side - cp.read first side - cp.read last side =
      -cp.slope triple side * (2 * cp.time mid - cp.time first - cp.time last) := by
    intro side
    linarith [hint side, hf side, hm side, hl side]
  have he : (1 + cp.slope triple false - cp.slope triple true) *
      (2 * cp.time mid - cp.time first - cp.time last) = 0 := by
    linarith [diff false, diff true, cp.time_eq first, cp.time_eq mid, cp.time_eq last]
  have hn := Readings.denom_pos (cp.upper 0 false) (cp.upper 0 true) (triple.side false) (triple.side true)
  have hz := (mul_eq_zero.mp he).resolve_left hn.ne'
  refine ⟨by linarith, fun side => ?_⟩
  have hh := diff side
  rw [hz, mul_zero] at hh
  linarith

end Coupler
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Nesting
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

variable {Coord Inner : Type} [Fintype Coord] [Fintype Inner]
  {region : Set (Timed Coord)} {inner : Set (Timed Inner)} {lo hi : ℝ} {cost : ℕ}

structure Projection (region : Set (Timed Coord)) (inner : Set (Timed Inner)) where
  lin : Timed Coord →ₗ[ℝ] Timed Inner
  preserves : ∀ pt, (lin pt).1 = pt.1
  maps : MapsTo lin region inner

namespace Projection

variable (proj : Projection region inner)

theorem broken {path cuts a b} (hp : Broken region path cuts a b) :
    Broken inner (proj.lin ∘ path) cuts a b := by
  refine ⟨proj.lin.continuous_of_finiteDimensional.comp hp.continuous,
    proj.maps.comp hp.inside, fun s t hs hst ht hz => ?_⟩
  change segment ℝ (proj.lin.toAffineMap (path s)) (proj.lin.toAffineMap (path t)) ⊆ _
  rw [← image_segment, image_comp]
  exact image_mono (hp.chord s t hs hst ht hz)

theorem transfer {read phase} (hc : Transfer inner read phase lo hi cost) :
    Transfer region (read ∘ proj.lin) phase lo hi cost := by
  intro path cuts a b hp hab hm hs
  apply hc _ _ _ _ (proj.broken hp) hab _ hs
  simpa only [Function.comp_apply, proj.preserves] using hm

def driver {buckets windows} (dr : Driver inner lo hi buckets windows cost) :
    Driver region lo hi buckets windows cost where
  phase := dr.phase
  contained := dr.contained
  read bucket := dr.read bucket ∘ proj.lin
  continuous bucket := (dr.continuous bucket).comp proj.lin.continuous_of_finiteDimensional
  work := dr.work
  anchors _ hf _ hl he he' := dr.anchors _ (proj.maps hf) _ (proj.maps hl)
    ((proj.preserves _).trans he) ((proj.preserves _).trans he')
  early bucket idx := proj.transfer (dr.early bucket idx)
  late bucket idx := proj.transfer (dr.late bucket idx)
  band bucket idx := proj.transfer (dr.band bucket idx)

end Projection

def Package.projection {Index : Type} [Fintype Index] (seq : Index → Package)
    (limit : ℕ) (idx : Index) : Projection ((Package.join seq).region limit) ((seq idx).region limit) :=
  ⟨Package.projectPoint seq idx, fun _ => rfl, fun _ hh => Package.join_admissible seq hh idx⟩

structure Bank where
  accepts : Program → Prop
  join : ∀ {Index : Type} [Fintype Index] (seq : Index → Program),
    (∀ idx, accepts (seq idx)) → accepts (Program.join seq)

def Package.Fits (pkg : Package) (bank : Bank) (size rows span : ℕ) : Prop :=
  bank.accepts pkg.prog ∧ pkg.size ≤ size ∧ pkg.rows ≤ rows ∧ ∀ row, pkg.span row ≤ span

theorem Phases.contains_overlap (ph : Phases) (side : Bool) :
    ph.bandLeft ≤ ph.overlapLeft side ∧ ph.overlapLeft side < ph.overlapRight side ∧
      ph.overlapRight side ≤ ph.bandRight := by
  cases side <;> simp [overlapLeft, overlapRight, ph.early, ph.late,
    (ph.early.trans ph.ordered).le, (ph.ordered.trans ph.late).le]

variable {count buckets windows : ℕ}

abbrev Drivers (region : Set (Timed Coord)) (episodes : Episodes count) (buckets windows cost : ℕ) :=
  ∀ idx, Driver region (episodes.left idx) (episodes.right idx) buckets windows cost

def childEpisodes {episodes : Episodes count} (dr : Drivers region episodes buckets windows cost)
    (letter : Fin buckets × Bool) : Episodes count where
  left idx := ((dr idx).phase letter.1).overlapLeft letter.2
  right idx := ((dr idx).phase letter.1).overlapRight letter.2
  positive idx := ((episodes.positive idx).trans ((dr idx).contained _).1).trans_le
    (((dr idx).phase _).contains_overlap _).1
  width idx := (((dr idx).phase _).contains_overlap _).2.1
  interior idx := (((dr idx).phase _).contains_overlap _).2.2.trans_lt
    (((dr idx).contained _).2.trans (episodes.interior idx))
  ordered := by
    intro first last hh
    exact ((((dr first).phase _).contains_overlap _).2.2.trans_lt ((dr first).contained _).2).trans
      (((episodes.ordered hh).trans ((dr last).contained _).1).trans_le
        (((dr last).phase _).contains_overlap _).1)

def Package.Hard (pkg : Package) (limit : ℕ) (episodes : Episodes count) (cost : ℕ) : Prop :=
  pkg.prog.Large limit ∧ ∀ idx, CrossingBound (pkg.region limit)
    (episodes.left idx) (episodes.right idx) (cost + 1)

def nestCost (windows cost mult : ℕ) : ℕ → ℕ
  | 0 => mult
  | depth + 1 => windows * min cost (nestCost windows cost mult depth)

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Iteration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

def Bank.Tracer (bank : Bank) (limit size span : ℕ) : Prop :=
  ∃ prog : Program, bank.accepts prog ∧ prog.Large limit ∧ Fintype.card prog.Coord ≤ size ∧
    ∀ idx, (prog.ancestors idx).ncard ≤ span

def Bank.Hard (bank : Bank) (limit count size rows span cost : ℕ) : Prop :=
  ∀ episodes : Episodes count, ∃ pkg : Package,
    pkg.Fits bank size rows span ∧ pkg.Hard limit episodes cost

def Bank.Drives (bank client : Bank) (count limit buckets windows size rows span
    outSize outRows outSpan : ℕ) : Prop :=
  ∀ clock resource : Package, clock.Fits bank size rows span → resource.Fits client size rows span →
    clock.prog.Large limit → resource.prog.Large limit →
    ∀ cost, CrossingBound (clock.region limit) 0 1 (2 * cost + 1) →
      CrossingBound (resource.region limit) 0 1 (2 * cost + 1) →
      ∀ episodes : Episodes count, ∃ pkg : Package,
        pkg.Fits bank outSize outRows outSpan ∧
        Nonempty (Drivers (pkg.region limit) episodes buckets windows cost)

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Budgets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Filter

namespace OAI.Geometry.Hirsch

def exponent (depth stage : ℕ) := 4 * (4 * (depth + 1)) ^ stage

def volume (root depth stage : ℕ) := root ^ exponent depth stage

structure Supply (degree scale depth root : ℕ) where
  bank : ℕ → Bank
  span : ℕ → ℕ
  monotone : Monotone span
  tracer : ∀ idx ≤ degree, (bank idx).Tracer root (volume root depth 0) (span 0)
  drive : ∀ stage idx, stage + idx < degree → ∀ rows ≥ scale,
    let size := volume root depth stage
    let windows := volume root depth degree
    (bank idx).Drives (bank (idx + 1)) scale root (size ^ 2) windows size rows (span stage)
      (size ^ 4) (windows ^ 32 * rows) (span (stage + 1))

def rowBudget (windows mult scale stage : ℕ) := windows ^ (33 * (stage + 1)) * (mult * scale)

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Scales
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Filter

namespace OAI.Geometry.Hirsch

def Supplies : Prop :=
  ∀ degree depth : ℕ, ∀ gamma : ℝ, 0 < gamma →
    ∃ base : ℕ, 2 ≤ base ∧ ∀ᶠ height : ℕ in atTop,
      let scale := base ^ height
      Nonempty (Supply degree scale depth (⌊(scale : ℝ)^gamma⌋₊ + 1))

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Scheduler
attribute [-simp] _root_.OAI.Geometry.Hirsch.Tuned.line_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module

namespace OAI.Geometry.Hirsch

structure Coloring (pkg : Package) (client : Program) (buckets : ℕ) where
  color : pkg.Row → Option (Fin buckets × client.Coord)
  covered : ∀ bucket idx, ∃ row, color row = some (bucket, idx)
  ordinary : ∀ coord, ∃ row, ∃ weight : ℝ, color row = none ∧ 0 < weight ∧
    pkg.block.coeff row = weight • LinearMap.proj coord

namespace Coloring

variable {pkg : Package} {client : Program} {buckets : ℕ} (paint : Coloring pkg client buckets)

def group (bucket : Fin buckets) (idx : client.Coord) : Set pkg.Row :=
  {row | paint.color row = some (bucket, idx)}

def represented (bucket : Fin buckets) (rows : Set pkg.Row) : Set client.Coord :=
  {idx | ∃ row ∈ rows, row ∈ paint.group bucket idx}

def touched (rows : Set pkg.Row) : Set (Fin buckets) :=
  {bucket | (paint.represented bucket rows).Nonempty}

def Probe (bucket : Fin buckets) (time tol : ℝ) : Prop :=
  ∀ usable rhs, (∀ row, |rhs row - (pkg.block.slice time).rhs row| < tol) →
    let sys := pkg.block.restriction usable rhs
    sys.Regular ∧ (pkg.prog.viable usable → ∀ pt ∈ sys.body.extremePoints ℝ,
      client.viable (paint.represented bucket (Subtype.val '' sys.active pt)))

def Anchor (time tol : ℝ) (bound : ℕ) : Prop :=
  ∀ vec, (∀ row, -tol < pkg.block.slack row (time, vec)) →
    (paint.touched {row | pkg.block.slack row (time, vec) < tol}).ncard ≤ bound

def variation (bucket : Fin buckets) (row : pkg.Row) : Vec client.Coord →ₗ[ℝ] ℝ :=
  match paint.color row with
  | none => 0
  | some (other, idx) => if other = bucket then LinearMap.proj idx else 0

theorem variation_group {bucket : Fin buckets} {idx row} (hr : row ∈ paint.group bucket idx) :
    paint.variation bucket row = LinearMap.proj idx := by
  simp [variation, show paint.color row = _ from hr]

theorem lift {bucket : Fin buckets} {pt : Timed pkg.prog.Coord} {tol : ℝ}
    (ht : 0 < tol) (probe : paint.Probe bucket pt.1 tol)
    {usable : Set pkg.prog.Coord} (hv : pkg.prog.viable usable) (selected : Set pkg.Row)
    (hsub : selected ⊆ pkg.block.retained usable)
    (hf : ∀ row, -tol < pkg.block.slack row pt)
    (hs : ∀ row ∈ selected, pkg.block.slack row pt < tol) :
    ∃ requests : Set client.Coord, client.viable requests ∧ paint.represented bucket selected ⊆ requests ∧
      ∃ lift : supported requests →ₗ[ℝ] supported usable, Function.Injective lift ∧
        ∀ dir row, row ∈ selected → pkg.block.coeff row (lift dir).val = paint.variation bucket row dir.val := by
  obtain ⟨rhs, hclose, hfeas, hact⟩ := pkg.block.perturb_restriction ht usable selected hf hs
  let sys := pkg.block.restriction usable rhs
  obtain ⟨reg, hviable⟩ := probe usable rhs hclose
  obtain ⟨best, hb, ha⟩ := System.complete_vertex (pkg.block.pointed usable rhs) hfeas
  let tight := sys.active best
  let requests := paint.represented bucket (Subtype.val '' tight)
  have hall : ∀ row (hr : row ∈ selected), (⟨row, hsub hr⟩ : pkg.block.retained usable) ∈ tight :=
    fun row hr => ha (hact _ hr)
  have hreq : paint.represented bucket selected ⊆ requests := by
    rintro idx ⟨row, hr, he⟩
    exact ⟨row, ⟨_, hall row hr, rfl⟩, he⟩
  let eval := sys.evaluation tight
  have heval : Function.Surjective eval := reg.surjective hb.1 Subset.rfl
  obtain ⟨inv, hinv⟩ := eval.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr heval)
  let values : supported requests →ₗ[ℝ] (tight → ℝ) :=
    LinearMap.pi fun row => (paint.variation bucket row.val.val).domRestrict _
  let lift := inv.comp values
  have he : ∀ dir (row : tight),
      pkg.block.coeff row.val.val (lift dir).val = paint.variation bucket row.val.val dir.val := by
    intro dir row
    exact congrFun (DFunLike.congr_fun hinv (values dir)) row
  refine ⟨requests, hviable hv best hb, hreq, lift, ?_, fun dir row hr => he dir ⟨_, hall row hr⟩⟩
  intro first last heq
  ext idx
  by_cases hi : idx ∈ requests
  · obtain ⟨_, ⟨row, hr, rfl⟩, hg⟩ := hi
    have hl := he first ⟨row, hr⟩
    have hu := he last ⟨row, hr⟩
    rw [heq, paint.variation_group hg] at hl
    rw [paint.variation_group hg] at hu
    exact hl.symm.trans hu
  · exact (first.property idx hi).trans (last.property idx hi).symm

end Coloring

structure Schedule (client : Program) {count : ℕ} (episodes : Episodes count) (buckets labels : ℕ) where
  pkg : Package
  paint : Coloring pkg client buckets
  phase : Fin count → Fin buckets → Phases
  contained : ∀ idx bucket, episodes.left idx < (phase idx bucket).bandLeft ∧
    (phase idx bucket).bandRight < episodes.right idx
  tol : ℝ
  positive : 0 < tol
  probe : ∀ idx bucket time, time ∈ Icc (phase idx bucket).bandLeft (phase idx bucket).bandRight →
    paint.Probe bucket time tol
  anchor : ∀ idx time, time = episodes.left idx ∨ time = episodes.right idx →
    paint.Anchor time tol (2 * labels * Fintype.card client.Coord)
  groupBound : ∀ bucket coord, (paint.group bucket coord).ncard ≤ 2 * labels
  spanBound : ∀ bucket (coords : Set client.Coord) (pick : client.Coord → pkg.Row),
    (∀ coord ∈ coords, pick coord ∈ paint.group bucket coord) →
      (pkg.prog.closure (⋃ coord ∈ coords, pkg.block.support (pick coord))).ncard ≤
        5 * (client.closure coords).ncard

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_RedSlacks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

namespace Blocking

variable {Coord Row : Type} [Fintype Coord] (block : Blocking Coord Row)

theorem eqOn_of_coeff_eq {first last : Vec Coord} (row : Row) (hle : first ≤ last)
    (he : block.coeff row first = block.coeff row last) : EqOn first last (block.support row) := by
  rw [block.expand row first, block.expand row last] at he
  have hh := (Finset.sum_eq_sum_iff_of_le (fun idx _ =>
    mul_le_mul_of_nonneg_left (hle idx) (block.weight_nonneg row idx))).mp he
  exact fun idx hi => mul_left_cancel₀ (block.weight_pos hi).ne' (hh idx (Finset.mem_univ _))

theorem support_nonempty (row : Row) : (block.support row).Nonempty := by
  by_contra hn
  have he : block.coeff row 1 = block.coeff row 0 := block.local_eq row (fun idx hi => (hn ⟨idx, hi⟩).elim)
  simp [(block.positive row).ne'] at he

theorem strict_pos (row : Row) {vec : Vec Coord} (hp : ∀ idx, 0 < vec idx) :
    0 < block.coeff row vec := by
  obtain ⟨idx, hi⟩ := block.support_nonempty row
  rw [block.expand]
  exact Finset.sum_pos' (fun other _ => mul_nonneg (block.weight_nonneg row other) (hp other).le)
    ⟨idx, Finset.mem_univ _, mul_pos (block.weight_pos hi) (hp idx)⟩

theorem support_bound [Finite Row] (hu : block.UnitWeights) (floor roof : ℝ) :
    ∃ bound, ∀ vec : Vec Coord, (∀ idx, floor ≤ vec idx) →
      ∀ row, block.coeff row vec ≤ roof → ∀ idx ∈ block.support row, vec idx ≤ bound := by
  obtain ⟨bound, hb⟩ := Finite.bddAbove_range
    (fun pair : Row × Coord => (roof - floor) / block.weight pair.1 pair.2 + floor)
  refine ⟨bound, fun vec hl row hr idx hi => le_trans ?_ (hb (mem_range_self (row, idx)))⟩
  let shifted := vec - fun _ => floor
  have he : block.coeff row shifted = block.coeff row vec - floor := by
    unfold shifted; rw [map_sub, hu.constant]
  have hh : block.weight row idx * (vec idx - floor) ≤ block.coeff row shifted := by
    rw [block.expand]
    exact Finset.single_le_sum (fun other _ =>
      mul_nonneg (block.weight_nonneg row other) (sub_nonneg.mpr (hl other))) (Finset.mem_univ idx)
  have ht : vec idx - floor ≤ (roof - floor) / block.weight row idx :=
    (le_div_iff₀ (block.weight_pos hi)).mpr (by linarith)
  linarith

end Blocking

namespace Coupler

variable {Coord Row Resource ResRow : Type} [Fintype Row] [Fintype Resource] [Finite ResRow]
  (cp : Coupler Coord Row Resource ResRow)

theorem slack_bound : ∃ bound > 0, ∀ vec slacks, (∀ side idx, 1 ≤ vec side idx) →
    cp.resPt vec slacks ∈ cp.res.system.body →
    (∀ idx, -bound ≤ slacks idx) ∧ ∀ row ∈ cp.res.system.active (cp.resPt vec slacks),
      ∀ idx ∈ cp.res.support row, slacks idx ≤ bound := by
  obtain ⟨bound, hb⟩ := cp.res.support_bound cp.resTune.unit (-1 - 2*cp.cap) 1
  refine ⟨max (1 + 2*cp.cap) bound, lt_of_lt_of_le (by linarith [cp.cap_ge]) (le_max_left ..), ?_⟩
  intro vec slacks hf hp
  have ht := cp.time_bound hf
  have hr : ∀ side, cp.read vec side ∈ Icc 0 cp.cap :=
    fun side => (cp.clockTune side).bound_mem (hf side) cp.cap_ge _ (abs_le.mp ht)
  have he : ∀ row, cp.rho * cp.res.slack row (cp.resPt vec slacks) =
      cp.res.coeff row slacks - cp.rho * (cp.res.slice (cp.time vec)).rhs row +
        (cp.read vec false + cp.read vec true) := by
    intro row
    rw [resPt, cp.resTune.slack, Tuned.line_some, sub_neg_eq_add]
  have hl : ∀ idx, -1 - 2*cp.cap ≤ slacks idx := by
    intro idx
    obtain ⟨row, hh⟩ := cp.resTune.unit.individual idx
    have hv := mul_nonneg cp.resTune.positive.le ((cp.res.feasible _).mp hp row)
    rw [he, hh, LinearMap.proj_apply] at hv
    linarith [(hr false).2, (hr true).2, (abs_le.mp (cp.resTune.rhs row _ ht)).1]
  refine ⟨fun idx => by linarith [hl idx, le_max_left (1 + 2*cp.cap) bound], ?_⟩
  intro row hh idx hi
  apply le_trans _ (le_max_right _ _)
  apply hb slacks hl row _ idx hi
  have hv := he row
  rw [(cp.res.tight _ _).mp hh, mul_zero] at hv
  linarith [(hr false).1, (hr true).1, (abs_le.mp (cp.resTune.rhs row _ ht)).2]

end Coupler

namespace Coloring

variable {pkg : Package} {client : Program} {buckets : ℕ}
  (paint : Coloring pkg client buckets) (bucket : Fin buckets)

instance instNonemptyElemRowGroup (idx : client.Coord) : Nonempty (paint.group bucket idx) :=
  (show (paint.group bucket idx).Nonempty from paint.covered bucket idx).to_subtype

instance instFintypeElemRowGroup (idx : client.Coord) : Fintype (paint.group bucket idx) := Fintype.ofFinite _

def minimum (pt : Timed pkg.prog.Coord) (idx : client.Coord) :=
  least (fun row : paint.group bucket idx => pkg.block.slack row pt)

theorem minimum_le (pt : Timed pkg.prog.Coord) {idx row} (hr : row ∈ paint.group bucket idx) :
    paint.minimum bucket pt idx ≤ pkg.block.slack row pt :=
  least_le (fun src : paint.group bucket idx => pkg.block.slack src pt) ⟨row, hr⟩

theorem minimum_concave (first last : Timed pkg.prog.Coord) (idx : client.Coord) :
    (paint.minimum bucket first idx + paint.minimum bucket last idx) / 2 ≤
      paint.minimum bucket ((1/2 : ℝ) • (first + last)) idx := by
  apply least_concave
  intro row
  simp only [Blocking.slack, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    map_smul, map_add, smul_eq_mul]
  linarith

def Pick (coords : Set client.Coord) := (idx : coords) → paint.group bucket idx.val

instance instFintypePick (coords : Set client.Coord) : Fintype (paint.Pick bucket coords) := by
  classical
  unfold Pick
  infer_instance

def picked {coords : Set client.Coord} (pick : paint.Pick bucket coords) (idx : client.Coord) :
    paint.group bucket idx := by
  classical
  exact if hi : idx ∈ coords then pick ⟨idx, hi⟩ else Classical.arbitrary _

theorem minimizing (coords : Set client.Coord) (pt : Timed pkg.prog.Coord) :
    ∃ pick : paint.Pick bucket coords, ∀ idx ∈ coords,
      pkg.block.slack (paint.picked bucket pick idx) pt = paint.minimum bucket pt idx := by
  choose pick hp using fun idx => least_attained (fun row : paint.group bucket idx => pkg.block.slack row pt)
  refine ⟨fun idx => pick idx.val, fun idx hi => ?_⟩
  simpa [picked, hi, minimum] using (hp idx).symm

end Coloring
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Machine
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

structure Machine where
  sched : Package
  clock : Package
  client : Program
  buckets : ℕ
  paint : Coloring sched client buckets
  ClockRow : Type
  ResRow : Type
  [clockFinite : Fintype ClockRow]
  [resFinite : Fintype ResRow]
  cp : Coupler clock.prog.Coord ClockRow client.Coord ResRow
  Piece : Type
  [pieceFinite : Fintype Piece]
  [pieceNonempty : Nonempty Piece]
  slope : Fin buckets → Bool → Piece → ℝ
  offset : Fin buckets → Bool → Piece → ℝ
  scale : ℝ
  positive : 0 < scale

attribute [instance] Machine.clockFinite Machine.resFinite Machine.pieceFinite Machine.pieceNonempty

namespace Machine

variable (mach : Machine)

abbrev Bucket := Fin mach.buckets
abbrev Slot := Option (mach.Bucket × Bool)
abbrev parts (slot : mach.Slot) : Package := Option.rec mach.sched (fun _ => mach.clock) slot
abbrev prog := Program.join fun slot => (mach.parts slot).prog
abbrev Coord := Package.Coords mach.parts
abbrev Point := Timed mach.Coord
abbrev Trip := Triple mach.ClockRow mach.ResRow
abbrev Picks (bucket : mach.Bucket) (tr : mach.Trip) :=
  mach.paint.Pick bucket (mach.cp.res.support tr.2.2)
abbrev Action := Σ bucket, Σ tr, mach.Picks bucket tr
abbrev Ordinary := {row : mach.sched.Row // mach.paint.color row = none}
abbrev FloorRow := mach.Bucket × Bool × mach.Piece × mach.clock.prog.Coord
abbrev Row := mach.Ordinary ⊕ mach.FloorRow ⊕ mach.Action

def schedPt : mach.Point →ₗ[ℝ] Timed mach.sched.prog.Coord :=
  Package.projectPoint mach.parts none

def clocks (bucket : mach.Bucket) : Vec mach.Coord →ₗ[ℝ] Coupler.Clocks mach.clock.prog.Coord :=
  LinearMap.pi fun side => Package.project mach.parts (some (bucket, side))

def minimum (bucket : mach.Bucket) (pt : mach.Point) : Vec mach.client.Coord :=
  mach.scale • mach.paint.minimum bucket (mach.schedPt pt)

def floor (bucket : mach.Bucket) (side : Bool) (time : ℝ) :=
  peak (fun piece => mach.slope bucket side piece * time + mach.offset bucket side piece)

def chosen (act : mach.Action) (idx : mach.client.Coord) : mach.sched.Row :=
  mach.paint.picked act.1 act.2.2 idx

theorem chosen_group (act : mach.Action) (idx : mach.client.Coord) :
    mach.chosen act idx ∈ mach.paint.group act.1 idx := (mach.paint.picked _ _ _).property

def chosenVec (act : mach.Action) (pt : mach.Point) : Vec mach.client.Coord :=
  fun idx => mach.scale * mach.sched.block.slack (mach.chosen act idx) (mach.schedPt pt)

def chosenMap (act : mach.Action) : Vec mach.Coord →ₗ[ℝ] Vec mach.client.Coord :=
  LinearMap.pi fun idx => (Package.combined mach.parts).coeff ⟨none, mach.chosen act idx⟩

def clockMap (act : mach.Action) (side : Bool) : Vec mach.Coord →ₗ[ℝ] ℝ :=
  (act.2.1.side side).elim 0 fun row =>
    ((mach.cp.clock side).coeff row).comp (Package.project mach.parts (some (act.1, side)))

def normal (act : mach.Action) : Vec mach.Coord →ₗ[ℝ] ℝ :=
  mach.cp.multiplier act.2.1 false • mach.clockMap act false +
    mach.cp.multiplier act.2.1 true • mach.clockMap act true +
    mach.scale • (mach.cp.res.coeff act.2.1.2.2).comp (mach.chosenMap act)

def actSlope (act : mach.Action) :=
  mach.scale * mach.cp.res.coeff act.2.1.2.2 (mach.sched.block.slope ∘ mach.chosen act)

def actOffset (act : mach.Action) :=
  mach.scale * mach.cp.res.coeff act.2.1.2.2 (mach.sched.block.offset ∘ mach.chosen act) -
    mach.cp.combined act.2.1 0 0

theorem clockMap_mono (act : mach.Action) (side : Bool) : Monotone (mach.clockMap act side) := by
  unfold clockMap
  cases act.2.1.side side with
  | none => exact monotone_const
  | some row => exact fun _ _ hh => (mach.cp.clock side).monotone row (fun _ => hh _)

theorem chosenMap_mono (act : mach.Action) : Monotone (mach.chosenMap act) :=
  fun _ _ hh _ => (Package.combined mach.parts).monotone _ hh

theorem normal_mono (act : mach.Action) : Monotone (mach.normal act) := by
  intro first last hh
  have hc := fun side => mul_le_mul_of_nonneg_left (mach.clockMap_mono act side hh)
    (mach.cp.mult_pos act.2.1 side).le
  exact add_le_add (add_le_add (hc false) (hc true))
    (mul_le_mul_of_nonneg_left (mach.cp.res.monotone _ (mach.chosenMap_mono act hh)) mach.positive.le)

theorem normal_pos (act : mach.Action) : 0 < mach.normal act 1 := by
  have hc : ∀ side, 0 ≤ mach.cp.multiplier act.2.1 side * mach.clockMap act side 1 := by
    intro side
    refine mul_nonneg (mach.cp.mult_pos _ _).le ?_
    simpa using mach.clockMap_mono act side (show (0 : Vec mach.Coord) ≤ 1 from zero_le_one)
  exact add_pos_of_nonneg_of_pos (add_nonneg (hc false) (hc true))
    (mul_pos mach.positive (mach.cp.res.strict_pos _ (fun _ => (Package.combined mach.parts).positive _)))

def block : Blocking mach.Coord mach.Row where
  coeff
    | .inl row => (Package.combined mach.parts).coeff ⟨none, row.val⟩
    | .inr (.inl (bucket, side, _, idx)) => LinearMap.proj ⟨some (bucket, side), idx⟩
    | .inr (.inr act) => mach.normal act
  slope
    | .inl row => mach.sched.block.slope row.val
    | .inr (.inl (bucket, side, piece, _)) => mach.slope bucket side piece
    | .inr (.inr act) => mach.actSlope act
  offset
    | .inl row => mach.sched.block.offset row.val
    | .inr (.inl (bucket, side, piece, _)) => mach.offset bucket side piece
    | .inr (.inr act) => mach.actOffset act
  monotone := by
    rintro (row | ⟨bucket, side, piece, idx⟩ | act)
    · exact (Package.combined mach.parts).monotone _
    · exact fun _ _ hh => hh _
    · exact mach.normal_mono act
  positive := by
    rintro (row | ⟨bucket, side, piece, idx⟩ | act)
    · exact (Package.combined mach.parts).positive _
    · exact zero_lt_one
    · exact mach.normal_pos act
  individual := by
    rintro ⟨_ | ⟨bucket, side⟩, idx⟩
    · obtain ⟨row, weight, hr, hw, he⟩ := mach.paint.ordinary idx
      refine ⟨.inl ⟨row, hr⟩, weight, hw, ?_⟩
      change (mach.sched.block.coeff row).comp _ = _
      rw [he]; rfl
    · exact ⟨.inr (.inl (bucket, side, Classical.arbitrary _, idx)), 1, one_pos, (one_smul _ _).symm⟩

theorem intercept_eq (act : mach.Action) (side : Bool) (vec : Vec mach.Coord) :
    mach.cp.intercept act.2.1 (mach.clocks act.1 vec) side =
      mach.clockMap act side vec + mach.cp.intercept act.2.1 0 side := by
  unfold Coupler.intercept Coupler.upper Tuned.upper clockMap
  dsimp only
  cases act.2.1.side side with
  | none => simp
  | some row => simp [clocks, sub_eq_add_neg]

theorem chosen_eq (act : mach.Action) (pt : mach.Point) :
    mach.chosenVec act pt = mach.scale • (mach.chosenMap act pt.2 -
      (pt.1 • (mach.sched.block.slope ∘ mach.chosen act) + mach.sched.block.offset ∘ mach.chosen act)) := by
  funext idx
  change mach.scale * (_ - (_ * pt.1 + _)) = mach.scale * (_ - (pt.1 * _ + _))
  rw [mul_comm _ pt.1]
  rfl

theorem slack_eq (act : mach.Action) (pt : mach.Point) :
    mach.block.slack (.inr (.inr act)) pt =
      mach.cp.combined act.2.1 (mach.clocks act.1 pt.2) (mach.chosenVec act pt) := by
  change mach.normal act pt.2 - (mach.actSlope act * pt.1 + mach.actOffset act) = _
  unfold normal actSlope actOffset Coupler.combined
  rw [intercept_eq, intercept_eq, chosen_eq]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_add,
    map_sub, map_smul, map_zero, smul_eq_mul]
  ring

end Machine
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Actions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Machine

variable (mach : Machine) (pt : mach.Point)

def reading (bucket : mach.Bucket) (pt : mach.Point) := mach.cp.time (mach.clocks bucket pt.2)

def resource (bucket : mach.Bucket) (pt : mach.Point) :=
  mach.cp.resPt (mach.clocks bucket pt.2) (mach.minimum bucket pt)

def clockImage (bucket : mach.Bucket) (side : Bool) (pt : mach.Point) :=
  mach.cp.clockPt (mach.clocks bucket pt.2) side

def Tight (act : mach.Action) := Sum.inr (.inr act) ∈ mach.block.system.active pt

def Active (bucket : mach.Bucket) := ∃ act, mach.Tight pt act ∧ act.1 = bucket

def selected : Set mach.sched.Row :=
  {row | (mach.paint.color row = none ∧ mach.sched.block.slack row (mach.schedPt pt) = 0) ∨
    ∃ act, mach.Tight pt act ∧ ∃ idx ∈ mach.cp.res.support act.2.1.2.2, mach.chosen act idx = row}

theorem continuous_reading (bucket : mach.Bucket) : Continuous (mach.reading bucket) :=
  mach.cp.continuous_time.comp ((mach.clocks bucket).continuous_of_finiteDimensional.comp continuous_snd)

theorem min_le_chosen (act : mach.Action) : mach.minimum act.1 pt ≤ mach.chosenVec act pt :=
  fun idx => mul_le_mul_of_nonneg_left (mach.paint.minimum_le _ _ (mach.chosen_group act idx))
    mach.positive.le

theorem tight_iff (act : mach.Action) :
    mach.Tight pt act ↔ mach.cp.combined act.2.1 (mach.clocks act.1 pt.2) (mach.chosenVec act pt) = 0 := by
  rw [Tight, Blocking.tight, slack_eq]

theorem minimizing_action (bucket : mach.Bucket) (tr : mach.Trip) :
    ∃ pick : mach.Picks bucket tr,
      mach.block.slack (.inr (.inr ⟨bucket, tr, pick⟩)) pt =
        mach.cp.combined tr (mach.clocks bucket pt.2) (mach.minimum bucket pt) := by
  obtain ⟨pick, hp⟩ := mach.paint.minimizing bucket (mach.cp.res.support tr.2.2) (mach.schedPt pt)
  refine ⟨pick, ?_⟩
  rw [slack_eq]
  unfold Coupler.combined
  have hh : mach.cp.res.coeff tr.2.2 (mach.chosenVec ⟨bucket, tr, pick⟩ pt) =
      mach.cp.res.coeff tr.2.2 (mach.minimum bucket pt) := by
    apply mach.cp.res.local_eq
    intro idx hi
    exact congrArg (mach.scale * ·) (hp idx hi)
  dsimp only
  rw [hh]

variable {pt}

theorem feasible_resource (hp : pt ∈ mach.block.system.body) (bucket : mach.Bucket) :
    mach.resource bucket pt ∈ mach.cp.res.system.body := by
  apply mach.cp.feasible_of_combined
  intro tr
  obtain ⟨pick, he⟩ := mach.minimizing_action pt bucket tr
  rw [← he]
  exact (mach.block.feasible pt).mp hp _

theorem floor_le (hp : pt ∈ mach.block.system.body) (bucket : mach.Bucket) (side : Bool)
    (idx : mach.clock.prog.Coord) : mach.floor bucket side pt.1 ≤ mach.clocks bucket pt.2 side idx := by
  obtain ⟨piece, he⟩ := peak_attained (fun piece => mach.slope bucket side piece * pt.1 +
    mach.offset bucket side piece)
  unfold floor
  rw [he]
  exact (mach.block.mem_slice pt).mpr hp (.inr (.inl (bucket, side, piece, idx)))

theorem of_tight (hp : pt ∈ mach.block.system.body) {act : mach.Action} (ht : mach.Tight pt act) :
    mach.cp.Active act.2.1 (mach.clocks act.1 pt.2) (mach.minimum act.1 pt) ∧
      EqOn (mach.minimum act.1 pt) (mach.chosenVec act pt) (mach.cp.res.support act.2.1.2.2) := by
  have hf := mach.feasible_resource hp act.1
  have hh := mach.cp.nonneg act.2.1 hf
  have hz := (mach.tight_iff pt act).mp ht
  have hm := mach.min_le_chosen pt act
  have hle := mach.cp.res.monotone act.2.1.2.2 hm
  have he : mach.cp.res.coeff act.2.1.2.2 (mach.minimum act.1 pt) =
      mach.cp.res.coeff act.2.1.2.2 (mach.chosenVec act pt) := by
    unfold Coupler.combined at hh hz
    linarith
  refine ⟨(mach.cp.zero_iff _ hf).mp ?_, mach.cp.res.eqOn_of_coeff_eq _ hm he⟩
  unfold Coupler.combined
  rw [he]
  exact hz

theorem tight_of_active (hp : pt ∈ mach.block.system.body) {bucket : mach.Bucket} {tr : mach.Trip}
    (ha : mach.cp.Active tr (mach.clocks bucket pt.2) (mach.minimum bucket pt)) :
    ∃ pick, mach.Tight pt ⟨bucket, tr, pick⟩ := by
  obtain ⟨pick, he⟩ := mach.minimizing_action pt bucket tr
  exact ⟨pick, (mach.block.tight _ _).mpr (he.trans ((mach.cp.zero_iff _ (mach.feasible_resource hp _)).mpr ha))⟩

theorem resource_selected (hp : pt ∈ mach.block.system.body) {bucket : mach.Bucket} {row}
    (hr : row ∈ mach.cp.res.system.active (mach.resource bucket pt)) :
    mach.cp.res.support row ⊆ mach.paint.represented bucket (mach.selected pt) := by
  obtain ⟨tr, ha, rfl⟩ := mach.cp.active_of_resource hr
  obtain ⟨pick, ht⟩ := mach.tight_of_active hp ha
  intro idx hi
  exact ⟨_, Or.inr ⟨_, ht, idx, hi, rfl⟩, mach.chosen_group ⟨bucket, tr, pick⟩ idx⟩

theorem active_iff {bucket : mach.Bucket} :
    mach.Active pt bucket ↔ bucket ∈ mach.paint.touched (mach.selected pt) := by
  constructor
  · rintro ⟨act, ht, rfl⟩
    obtain ⟨idx, hi⟩ := mach.cp.res.support_nonempty act.2.1.2.2
    exact ⟨idx, _, Or.inr ⟨act, ht, idx, hi, rfl⟩, mach.chosen_group act idx⟩
  · rintro ⟨idx, row, (⟨hn, _⟩ | ⟨act, ht, coord, _, rfl⟩), hr⟩
    · simp [Coloring.group, hn] at hr
    · exact ⟨act, ht, congrArg Prod.fst (Option.some.inj ((mach.chosen_group act coord).symm.trans hr))⟩

def Controlled (tol : ℝ) : Prop :=
  ∀ pt ∈ mach.block.system.body, pt.1 ∈ Icc (0 : ℝ) 1 →
    (∀ row, -tol < mach.sched.block.slack row (mach.schedPt pt)) ∧
      ∀ row ∈ mach.selected pt, mach.sched.block.slack row (mach.schedPt pt) < tol

def Floors : Prop := ∀ bucket side time, time ∈ Icc (0 : ℝ) 1 →
  mach.floor bucket side time ∈ Icc 1 mach.cp.cap

theorem controlled {bound tol : ℝ} (ht : 0 < tol) (hs : bound < mach.scale * tol)
    (hf : mach.Floors)
    (hb : ∀ vec slacks, (∀ side idx, 1 ≤ vec side idx) →
      mach.cp.resPt vec slacks ∈ mach.cp.res.system.body →
      (∀ idx, -bound ≤ slacks idx) ∧ ∀ row ∈ mach.cp.res.system.active (mach.cp.resPt vec slacks),
        ∀ idx ∈ mach.cp.res.support row, slacks idx ≤ bound) : mach.Controlled tol := by
  intro pt hp hx
  have hh := fun bucket => hb _ _ (fun side idx =>
    (hf bucket side _ hx).1.trans (mach.floor_le hp bucket side idx)) (mach.feasible_resource hp bucket)
  constructor
  · intro row
    cases he : mach.paint.color row with
    | none =>
      exact (neg_neg_of_pos ht).trans_le ((mach.block.feasible pt).mp hp (.inl ⟨row, he⟩))
    | some pair =>
      obtain ⟨bucket, idx⟩ := pair
      have hmin := (hh bucket).1 idx
      change -bound ≤ mach.scale * mach.paint.minimum bucket (mach.schedPt pt) idx at hmin
      apply lt_of_lt_of_le _ (mach.paint.minimum_le bucket _ he)
      apply lt_of_mul_lt_mul_left _ mach.positive.le
      linarith
  · rintro row (⟨_, he⟩ | ⟨act, ha, idx, hi, rfl⟩)
    · rwa [he]
    · obtain ⟨ha', he⟩ := mach.of_tight hp ha
      have hu := ((hh act.1).2 _ ha'.2 idx hi).trans_lt hs
      rw [he hi] at hu
      exact lt_of_mul_lt_mul_left hu mach.positive.le

end OAI.Geometry.Hirsch.Machine
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Generic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Filter Module
open scoped Topology

namespace OAI.Geometry.Hirsch

variable {Space Param Row : Type} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
  [FiniteDimensional ℝ Space] [NormedAddCommGroup Param] [NormedSpace ℝ Param]
  [FiniteDimensional ℝ Param] [Fintype Row]

namespace System

variable (sys : System Space Row)

def assign (rhs : Row → ℝ) : System Space Row := ⟨sys.normal, rhs⟩

def Generic (lin : Param →ₗ[ℝ] (Row → ℝ)) (rhs : Row → ℝ) : Prop :=
  ∀ rows : Set Row, (∃ pt, rows ⊆ (sys.assign rhs).active pt) →
    ∀ dir, ∃ shift, ∀ row ∈ rows, sys.normal row shift = lin dir row

omit [FiniteDimensional ℝ Space] [Fintype Row] in
theorem determining (rows : Set Row) (hd : sys.directions rows = ⊥) :
    ∃ solve : (Row → ℝ) →ₗ[ℝ] Space, ∀ rhs point, rows ⊆ (sys.assign rhs).active point → solve rhs = point := by
  obtain ⟨inv, hi⟩ := (sys.evaluation rows).exists_leftInverse_of_injective (by rw [ker_evaluation, hd])
  refine ⟨inv.comp (LinearMap.funLeft ℝ ℝ Subtype.val), fun rhs point hh => ?_⟩
  have he : (fun row : rows => rhs row.val) = sys.evaluation rows point :=
    funext fun row => (hh row.property).symm
  change inv (fun row : rows => rhs row.val) = _
  rw [he]
  exact DFunLike.congr_fun hi point

theorem closed_determining (rows : Set Row) (hd : sys.directions rows = ⊥) :
    IsClosed {rhs | ((sys.assign rhs).locus rows).Nonempty} := by
  obtain ⟨solve, hs⟩ := sys.determining rows hd
  have he : {rhs | ((sys.assign rhs).locus rows).Nonempty} =
      {rhs | (∀ row, rhs row ≤ sys.normal row (solve rhs)) ∧
        ∀ row ∈ rows, sys.normal row (solve rhs) = rhs row} := by
    ext rhs
    constructor
    · rintro ⟨point, hp⟩
      change solve rhs ∈ (sys.assign rhs).locus rows
      rwa [hs rhs point hp.2]
    · exact fun hh => ⟨solve rhs, hh⟩
  rw [he]
  simp only [ofPred_and, ofPred_forall]
  have hc := fun row => (sys.normal row).continuous_of_finiteDimensional.comp solve.continuous_of_finiteDimensional
  exact (isClosed_iInter fun row => isClosed_le (continuous_apply row) (hc row)).inter
    (isClosed_iInter fun row => isClosed_iInter fun _ => isClosed_eq (hc row) (continuous_apply row))

theorem stable_patterns (rhs : Row → ℝ) : ∀ᶠ other in 𝓝 rhs,
    ∀ rows : Set Row, sys.directions rows = ⊥ → ((sys.assign other).locus rows).Nonempty →
      ((sys.assign rhs).locus rows).Nonempty := by
  apply eventually_all.mpr
  intro rows
  by_cases hd : sys.directions rows = ⊥
  swap
  · exact Eventually.of_forall (fun _ hh => (hd hh).elim)
  by_cases hh : ((sys.assign rhs).locus rows).Nonempty
  · exact Eventually.of_forall (fun _ _ _ => hh)
  filter_upwards [(sys.closed_determining rows hd).isOpen_compl.mem_nhds hh] with other hn _ he
  exact (hn he).elim

end System
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_ProbeStability
attribute [-instance] _root_.OAI.Geometry.Hirsch.Coloring.instFintypeElemRowGroup _root_.OAI.Geometry.Hirsch.Coloring.instFintypePick _root_.OAI.Geometry.Hirsch.Coloring.instNonemptyElemRowGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Filter
open scoped Topology

namespace OAI.Geometry.Hirsch.Coloring

variable {pkg : Package} {client : Program} {buckets : ℕ} (paint : Coloring pkg client buckets)

abbrev Retained (pkg : Package) (usable : Set pkg.prog.Coord) := ↥(pkg.block.retained usable)

local instance instFintypeRetained (usable : Set pkg.prog.Coord) : Fintype (Retained pkg usable) := Fintype.ofFinite _

def vary (redOnly : Bool) : (pkg.Row → ℝ) →ₗ[ℝ] (pkg.Row → ℝ) := by
  classical
  exact LinearMap.pi fun row => if redOnly ∧ paint.color row = none then 0 else LinearMap.proj row

def restrictMap (usable : Set pkg.prog.Coord) (redOnly : Bool) :=
  (LinearMap.funLeft ℝ ℝ (Subtype.val : Retained pkg usable → pkg.Row)).comp (paint.vary redOnly)

@[simp] theorem vary_all (delta : pkg.Row → ℝ) : paint.vary false delta = delta := by
  ext row; simp [vary]

def Generic (redOnly : Bool) (rhs : pkg.Row → ℝ) : Prop :=
  ∀ usable, (pkg.block.restriction usable 0).Generic (paint.restrictMap usable redOnly) (rhs ∘ Subtype.val)

def VertexTest (bucket : Fin buckets) (rhs : pkg.Row → ℝ) : Prop :=
  ∀ usable, pkg.prog.viable usable →
    let sys := pkg.block.restriction usable rhs
    ∀ pt ∈ sys.body.extremePoints ℝ, client.viable (paint.represented bucket (Subtype.val '' sys.active pt))

def PatternTest (bucket : Fin buckets) (rhs : pkg.Row → ℝ) : Prop :=
  ∀ usable, pkg.prog.viable usable → ∀ rows : Set (Retained pkg usable),
    (pkg.block.restriction usable 0).directions rows = ⊥ →
    ((pkg.block.restriction usable rhs).locus rows).Nonempty →
    client.viable (paint.represented bucket (Subtype.val '' rows))

def Good (bucket : Fin buckets) (rhs : pkg.Row → ℝ) := paint.PatternTest bucket rhs ∧ paint.Generic false rhs

end OAI.Geometry.Hirsch.Coloring
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Slots
attribute [-simp] _root_.OAI.Geometry.Hirsch.Coloring.vary_all
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module

namespace OAI.Geometry.Hirsch.Machine

variable (mach : Machine)

def insertCoord (slot : mach.Slot) (idx : (mach.parts slot).prog.Coord) : mach.Coord := ⟨slot, idx⟩

abbrev proj (slot : mach.Slot) := Package.project mach.parts slot
abbrev embed (slot : mach.Slot) := Package.embed mach.parts slot

theorem embed_inj (slot : mach.Slot) : Function.Injective (mach.embed slot) :=
  Function.LeftInverse.injective (Package.project_embed mach.parts slot)

theorem embed_supported {usable : Set mach.Coord} {slot : mach.Slot} {dir}
    (hd : dir ∈ supported (mach.insertCoord slot ⁻¹' usable)) :
    mach.embed slot dir ∈ supported usable := by
  rintro ⟨other, idx⟩ hn
  change Package.project mach.parts other (Package.embed mach.parts slot dir) idx = 0
  by_cases he : other = slot
  · subst other
    rw [Package.project_embed]
    exact hd idx hn
  · rw [Package.project_embed_ne _ he]; rfl

theorem dim_embed {slot : mach.Slot} {small : Submodule ℝ (Vec (mach.parts slot).prog.Coord)}
    {big : Submodule ℝ (Vec mach.Coord)} (hh : ∀ dir ∈ small, mach.embed slot dir ∈ big) :
    finrank ℝ small ≤ finrank ℝ big := by
  apply LinearMap.finrank_le_finrank_of_injective (f := (mach.embed slot).restrict hh)
  exact fun _ _ he => Subtype.ext (mach.embed_inj slot (congrArg Subtype.val he))

theorem clockMap_eq (act : mach.Action) (side : Bool) (dir : Vec mach.Coord) :
    mach.clockMap act side dir = (act.2.1.side side).elim 0
      (fun row => (mach.cp.clock side).coeff row (mach.proj (some (act.1, side)) dir)) := by
  unfold clockMap
  cases act.2.1.side side <;> rfl

theorem clockMap_other (act : mach.Action) (side : Bool) {slot} (hn : some (act.1, side) ≠ slot)
    (dir : Vec (mach.parts slot).prog.Coord) : mach.clockMap act side (mach.embed slot dir) = 0 := by
  rw [clockMap_eq, show mach.proj _ (mach.embed slot dir) = 0 from Package.project_embed_ne _ hn dir]
  cases act.2.1.side side <;> simp

theorem chosenMap_eq (act : mach.Action) (dir : Vec mach.Coord) :
    mach.chosenMap act dir = fun idx => mach.sched.block.coeff (mach.chosen act idx) (mach.proj none dir) := rfl

theorem normal_sched (act : mach.Action) (dir : Vec mach.sched.prog.Coord) :
    mach.normal act (mach.embed none dir) = mach.scale * mach.cp.res.coeff act.2.1.2.2
      (fun idx => mach.sched.block.coeff (mach.chosen act idx) dir) := by
  have hz := fun side => mach.clockMap_other act side (slot := none) (by simp) dir
  have he : mach.proj none (mach.embed none dir) = dir := Package.project_embed _ _ _
  simp [normal, hz, chosenMap_eq, he]

theorem normal_clock (act : mach.Action) (bucket : mach.Bucket) (side : Bool)
    (dir : Vec mach.clock.prog.Coord) :
    mach.normal act (mach.embed (some (bucket, side)) dir) =
      if act.1 = bucket then mach.cp.multiplier act.2.1 side *
        (act.2.1.side side).elim 0 (fun row => (mach.cp.clock side).coeff row dir) else 0 := by
  let slot := some (bucket, side)
  have hn : mach.proj none (mach.embed slot dir) = 0 := Package.project_embed_ne _ (by simp [slot]) _
  have hz : mach.chosenMap act (mach.embed slot dir) = 0 := by
    rw [chosenMap_eq, hn]; ext; simp
  have he := mach.clockMap_other act (!side) (slot := slot) (by cases side <;> simp [slot]) dir
  have hh : mach.normal act (mach.embed slot dir) =
      mach.cp.multiplier act.2.1 side * mach.clockMap act side (mach.embed slot dir) := by
    cases side <;> simp_all [normal]
  rw [hh]
  split
  · rename_i h
    subst bucket
    rw [clockMap_eq, show mach.proj slot (mach.embed slot dir) = dir from Package.project_embed _ _ _]
  · rename_i h
    rw [mach.clockMap_other act side (slot := slot) (by simp [slot, h]), mul_zero]

def single {Index : Type} (idx : Index) : Vec Index := by
  classical exact Pi.single idx 1

theorem embed_single (slot : mach.Slot) (idx : (mach.parts slot).prog.Coord) :
    mach.embed slot (single idx) = single (mach.insertCoord slot idx) := by
  classical
  ext ⟨other, coord⟩
  change Package.project mach.parts other (Package.embed mach.parts slot (single idx)) coord = _
  by_cases he : other = slot
  · subst other
    rw [Package.project_embed]
    simp [single, insertCoord, Pi.single_apply]
  · rw [Package.project_embed_ne _ he]
    simp [single, insertCoord, he]

theorem support_sched (act : mach.Action) (idx : mach.sched.prog.Coord) :
    mach.insertCoord none idx ∈ mach.block.support (.inr (.inr act)) ↔
      ∃ coord ∈ mach.cp.res.support act.2.1.2.2, idx ∈ mach.sched.block.support (mach.chosen act coord) := by
  change mach.normal act (single (mach.insertCoord none idx)) ≠ 0 ↔ _
  rw [← embed_single, normal_sched, mul_ne_zero_iff_left mach.positive.ne']
  let vec := fun coord => mach.sched.block.weight (mach.chosen act coord) idx
  change mach.cp.res.coeff act.2.1.2.2 vec ≠ 0 ↔ _
  constructor
  · intro he
    by_contra! hn
    apply he
    rw [← map_zero (mach.cp.res.coeff _)]
    exact mach.cp.res.local_eq _ (fun coord hc => not_ne_iff.mp (hn coord hc))
  · rintro ⟨coord, hc, hi⟩ he
    have hn : 0 ≤ vec := fun coord => mach.sched.block.weight_nonneg _ _
    have hz := mach.cp.res.eqOn_of_coeff_eq _ hn ((map_zero _).trans he.symm) hc
    exact hi hz.symm

theorem support_clock (act : mach.Action) (bucket : mach.Bucket) (side : Bool)
    (idx : mach.clock.prog.Coord) :
    mach.insertCoord (some (bucket, side)) idx ∈ mach.block.support (.inr (.inr act)) ↔
      act.1 = bucket ∧ ∃ row, act.2.1.side side = some row ∧ idx ∈ (mach.cp.clock side).support row := by
  change mach.normal act (single (mach.insertCoord (some (bucket, side)) idx)) ≠ 0 ↔ _
  rw [← embed_single, normal_clock]
  by_cases he : act.1 = bucket
  · cases act.2.1.side side <;> simp [he, Blocking.support, single, (mach.cp.mult_pos _ _).ne']
  · simp [he]

theorem selected_retained {pt : mach.Point} {usable : Set mach.Coord}
    (hs : ∀ row ∈ mach.block.system.active pt, mach.block.support row ⊆ usable) :
    mach.selected pt ⊆ mach.sched.block.retained (mach.insertCoord none ⁻¹' usable) := by
  rintro row (⟨hn, hz⟩ | ⟨act, ht, idx, hi, rfl⟩) coord hc
  · let ordinary : mach.Row := .inl ⟨row, hn⟩
    apply hs ordinary ((mach.block.tight _ _).mpr hz)
    change mach.insertCoord none coord ∈ (Package.combined mach.parts).support ⟨none, row⟩
    rw [Package.support_combined]
    exact ⟨coord, hc, rfl⟩
  · exact hs _ ht ((mach.support_sched act coord).mpr ⟨idx, hi, hc⟩)

end OAI.Geometry.Hirsch.Machine
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_ResourceTransfer
attribute [-simp] _root_.OAI.Geometry.Hirsch.Coloring.vary_all
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module

namespace OAI.Geometry.Hirsch.Machine

variable (mach : Machine) {pt : mach.Point} {bucket : mach.Bucket} {limit : ℕ}

def region (limit : ℕ) := mach.block.admissible mach.prog.viable limit

theorem variation_selected (hp : pt ∈ mach.block.system.body) {dir : Vec mach.client.Coord}
    (hd : dir ∈ (mach.cp.res.slice 0).directions (mach.cp.res.system.active (mach.resource bucket pt)))
    {delta : Vec mach.sched.prog.Coord}
    (he : ∀ row ∈ mach.selected pt, mach.sched.block.coeff row delta = mach.paint.variation bucket row dir) :
    mach.embed none delta ∈ (mach.block.slice 0).directions (mach.block.system.active pt) := by
  apply (System.mem_directions _).mpr
  rintro (row | ⟨other, side, piece, idx⟩ | act) hr
  · change mach.sched.block.coeff row.val (mach.proj none (mach.embed none delta)) = 0
    rw [show mach.proj none (mach.embed none delta) = delta from Package.project_embed ..]
    have hz : mach.sched.block.slack row.val (mach.schedPt pt) = 0 := (mach.block.tight _ _).mp hr
    rw [he _ (Or.inl ⟨row.property, hz⟩)]
    simp [Coloring.variation, row.property]
  · change mach.proj (some (other, side)) (mach.embed none delta) idx = 0
    exact congrFun (Package.project_embed_ne mach.parts (by simp : some (other, side) ≠ none) delta) idx
  · change mach.normal act (mach.embed none delta) = 0
    rw [normal_sched]
    apply mul_eq_zero_of_right
    let src := act.2.1.2.2
    have hv : ∀ idx ∈ mach.cp.res.support src,
        mach.sched.block.coeff (mach.chosen act idx) delta = if act.1 = bucket then dir idx else 0 := by
      intro idx hi
      rw [he _ (Or.inr ⟨act, hr, idx, hi, rfl⟩)]
      have hh : mach.paint.color (mach.chosen act idx) = some (act.1, idx) := mach.chosen_group act idx
      simp only [Coloring.variation, hh]
      split <;> rfl
    by_cases hb : act.1 = bucket
    · have ht := (mach.of_tight hp hr).1.2
      change src ∈ mach.cp.res.system.active (mach.resource act.1 pt) at ht
      rw [hb] at ht
      exact (mach.cp.res.local_eq src (fun idx hi => by simpa [hb] using hv idx hi)).trans
        ((System.mem_directions _).mp hd src ht)
    · rw [← map_zero (mach.cp.res.coeff _)]
      exact mach.cp.res.local_eq src (fun idx hi => by simpa [hb] using hv idx hi)

theorem resource_transfer {tol : ℝ} (ht : 0 < tol) (controlled : mach.Controlled tol)
    (large : mach.client.Large limit) (hp : pt ∈ mach.region limit) (hx : pt.1 ∈ Icc (0 : ℝ) 1)
    (probe : mach.paint.Probe bucket pt.1 tol) :
    mach.Active pt bucket ∧ mach.resource bucket pt ∈ mach.cp.res.admissible mach.client.viable limit := by
  obtain ⟨hf, usable, hv, hs, hd⟩ := hp
  obtain ⟨hl, hu⟩ := controlled pt hf hx
  obtain ⟨requests, hviable, hreq, lift, hinj, he⟩ :=
    mach.paint.lift (pt := mach.schedPt pt) ht probe (hv none) (mach.selected pt)
      (mach.selected_retained hs) hl hu
  let small := mach.cp.res.nullspace (mach.cp.res.system.active (mach.resource bucket pt)) requests
  let big := mach.block.nullspace (mach.block.system.active pt) usable
  let inc := Submodule.inclusion (show small ≤ supported requests from inf_le_left)
  let proj := (mach.embed none).comp ((supported _).subtype.comp (lift.comp inc))
  have hmap : ∀ dir, proj dir ∈ big := by
    intro dir
    refine ⟨mach.embed_supported (lift (inc dir)).property, ?_⟩
    exact mach.variation_selected hf dir.property.2 (he (inc dir))
  have hi : Function.Injective (proj.codRestrict big hmap) := by
    intro first last heq
    have hh : lift (inc first) = lift (inc last) :=
      Subtype.ext (mach.embed_inj none (congrArg Subtype.val heq))
    exact Subtype.ext (congrArg (fun v : supported requests => v.val) (hinj hh))
  have hadm : mach.resource bucket pt ∈ mach.cp.res.admissible mach.client.viable limit :=
    ⟨mach.feasible_resource hf _, requests, hviable, fun row hr => (mach.resource_selected hf hr).trans hreq,
      (LinearMap.finrank_le_finrank_of_injective hi).trans hd⟩
  obtain ⟨row, hr⟩ := mach.cp.res.exists_tight large hadm
  obtain ⟨idx, hi⟩ := mach.cp.res.support_nonempty row
  exact ⟨mach.active_iff.mpr ⟨idx, mach.resource_selected hf hr hi⟩, hadm⟩

end OAI.Geometry.Hirsch.Machine
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_ClockTransfer
attribute [-simp] _root_.OAI.Geometry.Hirsch.Coloring.vary_all
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module

namespace OAI.Geometry.Hirsch.Machine

variable (mach : Machine) {pt : mach.Point} {bucket : mach.Bucket} {side : Bool} {limit : ℕ}

def Free (pt : mach.Point) (bucket : mach.Bucket) (side : Bool) : Prop :=
  ∀ idx, mach.floor bucket side pt.1 < mach.clocks bucket pt.2 side idx

theorem clock_variation (hp : pt ∈ mach.block.system.body) (free : mach.Free pt bucket side)
    {dir : Vec mach.clock.prog.Coord}
    (hd : mach.Active pt bucket → dir ∈ ((mach.cp.clock side).slice 0).directions
      ((mach.cp.clock side).system.active (mach.clockImage bucket side pt))) :
    mach.embed (some (bucket, side)) dir ∈ (mach.block.slice 0).directions (mach.block.system.active pt) := by
  apply (System.mem_directions _).mpr
  rintro (row | ⟨other, tag, piece, idx⟩ | act) hr
  · change mach.sched.block.coeff row.val (mach.proj none (mach.embed (some (bucket, side)) dir)) = 0
    rw [show mach.proj none (mach.embed (some (bucket, side)) dir) = 0 from
      Package.project_embed_ne _ (by simp) _, map_zero]
  · have hn : some (other, tag) ≠ some (bucket, side) := by
      intro he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      have hz := (mach.block.tight pt _).mp hr
      change mach.clocks other pt.2 tag idx - (mach.slope other tag piece * pt.1 +
        mach.offset other tag piece) = 0 at hz
      exact (free idx).not_ge ((sub_eq_zero.mp hz).le.trans
        (le_peak (fun pos => mach.slope other tag pos * pt.1 + mach.offset other tag pos) piece))
    exact congrFun (Package.project_embed_ne mach.parts hn dir) idx
  · change mach.normal act (mach.embed (some (bucket, side)) dir) = 0
    rw [normal_clock]
    split
    · rename_i he
      cases hh : act.2.1.side side with
      | none => simp
      | some row =>
        have ha := (mach.of_tight hp hr).1.1 side
        rw [hh, he, mach.cp.clock_tight] at ha
        have hz := (System.mem_directions _).mp (hd ⟨act, hr, he⟩) row ha
        exact mul_eq_zero_of_right _ hz
    · rfl

theorem clock_transfer (large : mach.clock.prog.Large limit) (hp : pt ∈ mach.region limit)
    (free : mach.Free pt bucket side) :
    mach.Active pt bucket ∧ mach.clockImage bucket side pt ∈
      (mach.cp.clock side).admissible mach.clock.prog.viable limit := by
  obtain ⟨hf, usable, hv, hs, hd⟩ := hp
  let slot := some (bucket, side)
  let part := mach.insertCoord slot ⁻¹' usable
  let big := mach.block.nullspace (mach.block.system.active pt) usable
  have hact : mach.Active pt bucket := by
    by_contra hn
    have hh : finrank ℝ (supported part) ≤ finrank ℝ big :=
      mach.dim_embed (slot := slot) (fun dir hdir =>
        ⟨mach.embed_supported hdir, mach.clock_variation hf free (fun ha => (hn ha).elim)⟩)
    rw [finrank_supported] at hh
    exact (large part (hv slot)).not_ge (hh.trans hd)
  refine ⟨hact, (mach.cp.clockTune side).image_feasible _ _, part, hv slot, ?_, ?_⟩
  · intro row hr idx hi
    obtain ⟨act, ht, he⟩ := hact
    have ha := (mach.of_tight hf ht).1
    subst bucket
    obtain ⟨tr, htr, hside⟩ := mach.cp.active_of_clock ⟨act.2.1, ha⟩ hr
    obtain ⟨pick, ht'⟩ := mach.tight_of_active hf htr
    exact hs _ ht' ((mach.support_clock _ _ _ _).mpr ⟨rfl, row, hside, hi⟩)
  · apply le_trans _ hd
    exact mach.dim_embed (slot := slot) (fun dir hdir =>
      ⟨mach.embed_supported hdir.1, mach.clock_variation hf free (fun _ => hdir.2)⟩)

theorem time_bound (floors : mach.Floors) (hp : pt ∈ mach.block.system.body)
    (hx : pt.1 ∈ Icc (0 : ℝ) 1) (bucket : mach.Bucket) : |mach.reading bucket pt| ≤ mach.cp.cap :=
  mach.cp.time_bound (fun side idx => (floors bucket side _ hx).1.trans (mach.floor_le hp _ _ idx))

theorem lower (floors : mach.Floors) (hp : pt ∈ mach.block.system.body)
    (hx : pt.1 ∈ Icc (0 : ℝ) 1) (bucket : mach.Bucket) (side : Bool) :
    mach.floor bucket side pt.1 - 1/32 ≤ mach.cp.read (mach.clocks bucket pt.2) side :=
  (mach.cp.clockTune side).lower (mach.time_bound floors hp hx bucket)
    (mach.floor_le hp bucket side) (floors bucket side _ hx).2

theorem upper (floors : mach.Floors) (hp : pt ∈ mach.block.system.body)
    (hx : pt.1 ∈ Icc (0 : ℝ) 1) (hn : ¬mach.Free pt bucket side) :
    mach.cp.read (mach.clocks bucket pt.2) side ≤ mach.floor bucket side pt.1 + 1/32 := by
  unfold Free at hn
  push Not at hn
  obtain ⟨idx, hh⟩ := hn
  exact (mach.cp.clockTune side).upper_of_attained (mach.time_bound floors hp hx bucket)
    ⟨idx, le_antisymm hh (mach.floor_le hp _ _ _)⟩

def phaseValue (bucket : mach.Bucket) (time : ℝ) :=
  mach.floor bucket false time - mach.floor bucket true time

theorem inactive_reading (floors : mach.Floors) (large : mach.clock.prog.Large limit)
    (hp : pt ∈ mach.region limit) (hx : pt.1 ∈ Icc (0 : ℝ) 1) (hn : ¬mach.Active pt bucket) :
    |mach.reading bucket pt - mach.phaseValue bucket pt.1| ≤ 1/16 := by
  have hl := mach.lower floors hp.1 hx bucket
  have hu := fun side => mach.upper floors hp.1 hx
    (show ¬mach.Free pt bucket side from fun hh => hn (mach.clock_transfer large hp hh).1)
  rw [reading, mach.cp.time_eq, phaseValue, abs_le]
  constructor <;> linarith [hl true, hl false, hu true, hu false]

theorem free_of_phase (floors : mach.Floors) (hp : pt ∈ mach.block.system.body)
    (hx : pt.1 ∈ Icc (0 : ℝ) 1) (hr : mach.reading bucket pt ∈ Icc (1/4) (3/4))
    (he : mach.phaseValue bucket pt.1 = if side then 1 else 0) : mach.Free pt bucket side := by
  by_contra hn
  have hl := mach.lower floors hp hx bucket (!side)
  have hu := mach.upper floors hp hx hn
  rw [reading, mach.cp.time_eq] at hr
  cases side <;> simp [phaseValue] at he hl <;> linarith [hr.1, hr.2]

end OAI.Geometry.Hirsch.Machine
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Windows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

abbrev Kind := Option Bool

def Kind.position : Kind → ℝ
  | some false => 2
  | some true => 6
  | none => 10

theorem Kind.bounds (kind : Kind) : 2 ≤ kind.position ∧ kind.position ≤ 10 := by
  rcases kind with _ | (_ | _) <;> norm_num [position]

namespace Windows

variable {count : ℕ} (hc : 0 < count)

def center (kind : Kind) (idx : Fin count) := 16 * (idx.val : ℝ) + kind.position

theorem separated {kind other : Kind} {idx pos : Fin count} (hn : (kind, idx) ≠ (other, pos)) :
    4 ≤ |center kind idx - center other pos| := by
  unfold center
  obtain ⟨hl, hu⟩ := kind.bounds
  obtain ⟨hl', hu'⟩ := other.bounds
  rcases lt_trichotomy idx pos with hh | rfl | hh
  · have he : (idx.val : ℝ) + 1 ≤ pos.val := by exact_mod_cast hh
    rw [le_abs]; right; linarith
  · rcases kind with _ | (_ | _) <;> rcases other with _ | (_ | _) <;>
      simp_all [Kind.position] <;> norm_num
  · have he : (pos.val : ℝ) + 1 ≤ idx.val := by exact_mod_cast hh
    rw [le_abs]; left; linarith

def place (kind : Kind) : Placement (Fin count) where
  speed := 32 * count
  positive := by positivity
  center := center kind
  separated := fun hn => separated (fun he => hn (Prod.mk.inj he).2)

def atPos (count : ℕ) (pos : ℝ) := 1/4 + pos / (32 * count)

include hc in
theorem increasing : StrictMono (atPos count) := by
  intro first last hh
  unfold atPos
  gcongr

theorem axis_at (kind : Kind) (pos : ℝ) : (place hc kind).axis (atPos count pos) = pos := by
  unfold Placement.axis atPos place
  dsimp only
  field_simp
  ring

def start (idx : Fin count) := atPos count (16 * idx.val + 1)
def stop (idx : Fin count) := atPos count (16 * idx.val + 13)

theorem start_gt (idx : Fin count) : 1/4 < start idx := by
  have hp := idx.isLt
  unfold start atPos
  have : 0 < count := by omega
  exact lt_add_of_pos_right _ (by positivity)

theorem stop_lt (idx : Fin count) : stop idx < 3/4 := by
  have hp : (idx.val : ℝ) + 1 ≤ count := by exact_mod_cast idx.isLt
  have hh : 0 < (count : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) idx.val]
  unfold stop atPos
  have he : (16 * (idx.val : ℝ) + 13) / (32 * count) < 1/2 :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith)
  linarith

def work : Episodes count where
  left := start
  right := stop
  positive idx := lt_trans (by norm_num) (start_gt idx)
  interior idx := lt_trans (stop_lt idx) (by norm_num)
  width idx := increasing hc (by linarith)
  ordered := by
    intro first last hh
    have he : (first.val : ℝ) + 1 ≤ last.val := by exact_mod_cast hh
    exact increasing hc (by linarith)

variable (kind : Kind) (idx : Fin count)

def left := atPos count (center kind idx - 1/4)
def right := atPos count (center kind idx + 1/4)

include hc in
theorem bounds : start idx ≤ left kind idx ∧ left kind idx < right kind idx ∧ right kind idx ≤ stop idx := by
  obtain ⟨hl, hu⟩ := kind.bounds
  exact ⟨(increasing hc (by unfold center; linarith)).le, increasing hc (by linarith),
    (increasing hc (by unfold center; linarith)).le⟩

theorem local_left : (place hc kind).localTime idx (left kind idx) = 0 := by
  rw [Placement.localTime, left, axis_at]
  change 2 * (center kind idx - 1/4 - center kind idx) + 1/2 = 0
  ring

theorem local_right : (place hc kind).localTime idx (right kind idx) = 1 := by
  rw [Placement.localTime, right, axis_at]
  change 2 * (center kind idx + 1/4 - center kind idx) + 1/2 = 1
  ring

theorem in_window {time : ℝ} (ht : time ∈ Icc (left kind idx) (right kind idx)) :
    time ∈ (place hc kind).window idx := by
  have hm : Monotone (place hc kind).axis := by
    intro first last hh
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hh _) (place hc kind).positive.le
  have hl := hm ht.1
  have hr := hm ht.2
  rw [left, axis_at] at hl
  rw [right, axis_at] at hr
  change |(place hc kind).axis time - center kind idx| ≤ 1/4
  rw [abs_le]
  constructor <;> linarith

end Windows
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Straightening
attribute [-simp] _root_.OAI.Geometry.Hirsch.Coloring.vary_all
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

def avg {Space : Type} [AddCommGroup Space] [Module ℝ Space] (first last : Space) :=
  (1/2 : ℝ) • (first + last)

theorem avg_mem {Space : Type} [AddCommGroup Space] [Module ℝ Space] (first last : Space) :
    avg first last ∈ openSegment ℝ first last :=
  ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, (smul_add ..).symm⟩

def ConcaveMid {Coord : Type} (first mid last : Timed Coord) : Prop :=
  mid.1 = (first.1 + last.1) / 2 ∧ avg first.2 last.2 ≤ mid.2

theorem Placement.decode_mid {Coord Index : Type} (place : Placement Index) (bound : ℝ) (idx : Index)
    {first mid last : Timed Coord} (hm : ConcaveMid first mid last) :
    ConcaveMid (place.decode bound idx first) (place.decode bound idx mid) (place.decode bound idx last) := by
  obtain ⟨ht, hv⟩ := hm
  have hh : place.shift bound idx mid.1 =
      (place.shift bound idx first.1 + place.shift bound idx last.1) / 2 := by
    rw [ht]; unfold shift tangent axis; ring
  constructor
  · simp only [decode, localTime, axis, ht] <;> ring
  · intro coord
    specialize hv coord
    simp only [avg, decode, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, hh] at *
    linarith

namespace Machine

variable (mach : Machine) {first last : mach.Point} {bucket : mach.Bucket}

theorem readings_mid (hf : first ∈ mach.block.system.body) (hl : last ∈ mach.block.system.body)
    (ha : mach.Active (avg first last) bucket) :
    mach.reading bucket (avg first last) = (mach.reading bucket first + mach.reading bucket last) / 2 ∧
    ∀ side, mach.cp.read (mach.clocks bucket (avg first last).2) side =
      (mach.cp.read (mach.clocks bucket first.2) side + mach.cp.read (mach.clocks bucket last.2) side) / 2 := by
  obtain ⟨act, ht, rfl⟩ := ha
  have hm := avg_mem first last
  have hp := mach.block.system.convex_body.segment_subset hf hl (openSegment_subset_segment _ _ _ hm)
  have he := (System.active_openSegment hf hl hm).subset ht
  exact mach.cp.affine_read act.2.1 (by simp [avg, map_smul, map_add])
    (mach.of_tight hf he.1).1.1 (mach.of_tight hp ht).1.1 (mach.of_tight hl he.2).1.1

theorem clock_mid (hf : first ∈ mach.block.system.body) (hl : last ∈ mach.block.system.body)
    (ha : mach.Active (avg first last) bucket) (side : Bool) :
    ConcaveMid (mach.clockImage bucket side first) (mach.clockImage bucket side (avg first last))
      (mach.clockImage bucket side last) := by
  obtain ⟨ht, hr⟩ := mach.readings_mid hf hl ha
  refine ⟨ht, fun idx => le_of_eq ?_⟩
  simp only [clockImage, Coupler.clockPt, Tuned.image, hr, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  simp only [avg, Prod.smul_snd, Prod.snd_add, map_smul, map_add, Pi.smul_apply, Pi.sub_apply,
    Pi.add_apply, smul_eq_mul]
  ring

theorem resource_mid (hf : first ∈ mach.block.system.body) (hl : last ∈ mach.block.system.body)
    (ha : mach.Active (avg first last) bucket) :
    ConcaveMid (mach.resource bucket first) (mach.resource bucket (avg first last))
      (mach.resource bucket last) := by
  obtain ⟨ht, hr⟩ := mach.readings_mid hf hl ha
  refine ⟨ht, fun idx => ?_⟩
  have he : mach.schedPt (avg first last) = avg (mach.schedPt first) (mach.schedPt last) := by
    simp [avg]
  have hh := mach.paint.minimum_concave bucket (mach.schedPt first) (mach.schedPt last) idx
  change _ ≤ mach.paint.minimum bucket (avg _ _) idx at hh
  rw [← he] at hh
  have hv := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh mach.positive.le)
    (inv_nonneg.mpr mach.cp.resTune.positive.le)
  simp only [resource, Coupler.resPt, Tuned.image, hr, minimum, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]
  simp only [avg, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at hv ⊢
  linarith

end Machine

structure Overlay (pkg : Package) (count : ℕ) (kind : Kind) (cap : ℝ) where
  countPos : 0 < count
  bound : ℝ
  positive : 0 < bound
  bounded : (Windows.place countPos kind).Bounded pkg.block.normalize cap bound

namespace Overlay

variable {pkg : Package} {count : ℕ} {kind : Kind} {cap : ℝ}

def make (pkg : Package) (hc : 0 < count) (kind : Kind) (cap : ℝ) : Overlay pkg count kind cap :=
  let hh := (Windows.place hc kind).bounded pkg.block.normalize cap
  ⟨hc, hh.choose, hh.choose_spec.1, hh.choose_spec.2⟩

variable (over : Overlay pkg count kind cap)

abbrev Rows (pkg : Package) (count : ℕ) := Placement.Rows (Fin count) pkg.prog.Coord pkg.Row

def block : Blocking pkg.prog.Coord (Rows pkg count) :=
  letI : Nonempty (Fin count) := Fin.pos_iff_nonempty.mp over.countPos
  (Windows.place over.countPos kind).overlay pkg.block.normalize over.bound

theorem transfer {Coord : Type} [Fintype Coord] {region : Set (Timed Coord)}
    (read : Timed Coord → ℝ) (hc : Continuous read) (image : Timed Coord → Timed pkg.prog.Coord)
    (htime : ∀ pt, (image pt).1 = read pt) {phase : Set ℝ} {limit cost : ℕ}
    (good : ∀ pt ∈ region, pt.1 ∈ phase → read pt ∈ Icc (1/4) (3/4) →
      |read pt| ≤ cap ∧ image pt ∈ over.block.admissible pkg.prog.viable limit)
    (mid : ∀ first ∈ region, ∀ last ∈ region, avg first last ∈ region →
      (avg first last).1 ∈ phase → read (avg first last) ∈ Icc (1/4) (3/4) →
      ConcaveMid (image first) (image (avg first last)) (image last))
    (bound : CrossingBound (pkg.region limit) 0 1 (2 * cost + 1)) (idx : Fin count) :
    Transfer region read phase (Windows.start idx) (Windows.stop idx) cost := by
  let : Nonempty (Fin count) := Fin.pos_iff_nonempty.mp over.countPos
  let place := Windows.place over.countPos kind
  let decode := fun pt => place.decode over.bound idx (image pt)
  obtain ⟨hl, hw, hr⟩ := Windows.bounds over.countPos kind idx
  have hsub := Icc_subset_Icc ((Windows.start_gt idx).le.trans hl) (hr.trans (Windows.stop_lt idx).le)
  refine transfer_of_chords hc decode hw hl hr ?_ ?_ ?_ bound
  · intro pt _ he
    change place.localTime idx (image pt).1 = 0
    rw [htime, he]; exact Windows.local_left ..
  · intro pt _ he
    change place.localTime idx (image pt).1 = 1
    rw [htime, he]; exact Windows.local_right ..
  intro first last hh
  have hadm : ∀ pt ∈ segment ℝ first last, decode pt ∈ pkg.region limit := by
    intro pt hp
    obtain ⟨hf, hphase, hwin⟩ := hh pt hp
    obtain ⟨ht, ha⟩ := good pt hf hphase (hsub hwin)
    rw [Package.region, ← pkg.block.admissible_normalize]
    apply place.decode_admissible _ pkg.block.unit_normalize over.positive over.bounded _ _ ha
    · rwa [htime]
    · rw [htime]; exact Windows.in_window _ _ _ hwin
  have hf := left_mem_segment ℝ first last
  have hl := right_mem_segment ℝ first last
  have hm := openSegment_subset_segment _ _ _ (avg_mem first last)
  obtain ⟨hp, hx, hw⟩ := hh _ hm
  have hmid := place.decode_mid over.bound idx (mid _ (hh _ hf).1 _ (hh _ hl).1 hp hx (hsub hw))
  obtain ⟨hs, ht⟩ := pkg.block.two_chords (hadm _ hf) (hadm _ hm) (hadm _ hl) hmid.1 hmid.2
  exact ⟨2, le_rfl, Links.cons hs (Links.cons ht (Links.nil _))⟩

end Overlay
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Floors
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

namespace Episodes

variable {count : ℕ} (ep : Episodes count)

def carrier (scale : ℝ) (idx : Fin count) (time : ℝ) :=
  ∑ pos : Fin count, if pos < idx then scale * (time - ep.right pos) - 1 else 0

theorem carrier_affine (scale : ℝ) (idx : Fin count) (time : ℝ) :
    (ep.carrier scale idx 1 - ep.carrier scale idx 0) * time + ep.carrier scale idx 0 =
      ep.carrier scale idx time := by
  unfold carrier
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro pos _
  split <;> ring

theorem carrier_dominates {scale : ℝ} (hs : 0 < scale)
    (hg : ∀ first last, first < last → 2 ≤ scale * (ep.left last - ep.right first))
    {idx other : Fin count} (hn : idx ≠ other) {time : ℝ} (ht : time ∈ Icc (ep.left idx) (ep.right idx)) :
    1 ≤ ep.carrier scale idx time - ep.carrier scale other time := by
  let val := fun pos => scale * (time - ep.right pos) - 1
  have hl : ∀ pos < idx, 1 ≤ val pos := by
    intro pos hp
    unfold val
    linarith [hg _ _ hp, mul_le_mul_of_nonneg_left ht.1 hs.le]
  have hr : ∀ pos, idx ≤ pos → val pos ≤ -1 := by
    intro pos hp
    have hh : time ≤ ep.right pos := by
      rcases hp.eq_or_lt with rfl | hh
      · exact ht.2
      · exact ht.2.trans ((ep.ordered hh).trans (ep.width pos)).le
    unfold val
    linarith [mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr hh)]
  let term := fun pos => (if pos < idx then val pos else 0) - (if pos < other then val pos else 0)
  have hh : ∀ pos, 0 ≤ term pos := by
    intro pos
    unfold term
    specialize hl pos
    specialize hr pos
    split <;> split <;> grind
  unfold carrier
  rw [← Finset.sum_sub_distrib]
  change 1 ≤ ∑ pos, term pos
  rcases lt_or_gt_of_ne hn with he | he
  · apply le_trans _ (Finset.single_le_sum (fun pos _ => hh pos) (Finset.mem_univ idx))
    simp [term, he]
    linarith [hr idx le_rfl]
  · apply le_trans _ (Finset.single_le_sum (fun pos _ => hh pos) (Finset.mem_univ other))
    simpa [term, he] using hl other he

end Episodes

namespace Phases

def ramp (ph : Phases) (side : Bool) (time : ℝ) :=
  (time - ph.earlyEnd) / (ph.lateStart - ph.earlyEnd) - if side then 1 else 0

theorem ramp_early (ph : Phases) {time : ℝ} (ht : time ≤ ph.earlyEnd) (side : Bool) :
    ph.ramp side time ≤ 0 := by
  have hh := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr ph.ordered.le)
  cases side <;> simp [ramp] <;> linarith

theorem ramp_late (ph : Phases) {time : ℝ} (ht : ph.lateStart ≤ time) (side : Bool) :
    0 ≤ ph.ramp side time := by
  have hh : 1 ≤ (time - ph.earlyEnd) / (ph.lateStart - ph.earlyEnd) :=
    (le_div_iff₀ (sub_pos.mpr ph.ordered)).mpr (by linarith)
  cases side <;> simp [ramp] <;> linarith

end Phases

variable {count buckets : ℕ} [NeZero count]

structure Floors (ep : Episodes count) (phase : Fin count → Fin buckets → Phases) where
  carrierScale : ℝ
  positive : 0 < carrierScale
  gaps : ∀ first last, first < last → 2 ≤ carrierScale * (ep.left last - ep.right first)
  rampBound : ℝ
  boundPos : 0 < rampBound
  bounded : ∀ idx bucket side time, time ∈ Icc (0 : ℝ) 1 → (phase idx bucket).ramp side time ≤ rampBound

namespace Floors

variable {ep : Episodes count} {phase : Fin count → Fin buckets → Phases}

variable (floors : Floors ep phase)

def base (idx : Fin count) (time : ℝ) := 1 + floors.rampBound * ep.carrier floors.carrierScale idx time

def piece (bucket : Fin buckets) (side : Bool) (pos : Fin count × Bool) (time : ℝ) :=
  floors.base pos.1 time + if pos.2 then (phase pos.1 bucket).ramp side time else 0

omit [NeZero count] in
theorem affine (bucket side pos time) :
    (floors.piece bucket side pos 1 - floors.piece bucket side pos 0) * time +
      floors.piece bucket side pos 0 = floors.piece bucket side pos time := by
  unfold piece base
  rw [← ep.carrier_affine floors.carrierScale pos.1 time]
  simp only [Phases.ramp, div_eq_mul_inv]
  split <;> ring

def value (bucket : Fin buckets) (side : Bool) (time : ℝ) :=
  peak (fun pos => floors.piece bucket side pos time)

theorem lower (bucket side time) : 1 ≤ floors.value bucket side time := by
  have hh := le_peak (fun pos => floors.piece bucket side pos time) (0, false)
  change floors.piece bucket side (0, false) time ≤ floors.value bucket side time at hh
  simpa [piece, base, Episodes.carrier] using hh

theorem on_episode (idx bucket side) {time : ℝ} (ht : time ∈ Icc (ep.left idx) (ep.right idx)) :
    floors.value bucket side time = floors.base idx time + max 0 ((phase idx bucket).ramp side time) := by
  let val := fun pos => floors.piece bucket side pos time
  apply le_antisymm
  · obtain ⟨⟨other, tag⟩, he⟩ := peak_attained val
    change peak val ≤ _
    rw [he]
    by_cases hn : idx = other
    · subst other
      cases tag <;> simp [val, piece]
    have hb := floors.bounded other bucket side time
      ⟨(ep.positive idx).le.trans ht.1, ht.2.trans (ep.interior idx).le⟩
    have hd := mul_le_mul_of_nonneg_left (ep.carrier_dominates floors.positive floors.gaps hn ht)
      floors.boundPos.le
    have hz := le_max_left 0 ((phase idx bucket).ramp side time)
    cases tag <;> simp only [val, piece, base, Bool.false_eq_true, ↓reduceIte] <;> linarith [floors.boundPos]
  · rw [add_max]
    exact max_le (le_peak val (idx, false)) (le_peak val (idx, true))

end Floors
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Assembly
attribute [-simp] _root_.OAI.Geometry.Hirsch.Coloring.vary_all
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

structure Assembly (clock res : Package) {count buckets labels : ℕ} {ep : Episodes count}
    (sch : Schedule res.prog ep buckets labels) (windows : ℕ) [NeZero count] where
  floors : Floors ep sch.phase
  cap : ℝ
  cap_ge : 1 ≤ cap
  bounded : ∀ bucket side time, time ∈ Icc (0 : ℝ) 1 → floors.value bucket side time ≤ cap
  upper : ∀ side, Overlay clock windows (some side) cap
  lower : Overlay res windows none cap
  rho : ℝ
  tuneUpper : ∀ side, Tuned (upper side).block cap rho
  tuneLower : Tuned lower.block cap rho

namespace Assembly

variable {clock res : Package} {count buckets labels windows : ℕ} [NeZero count]
  {ep : Episodes count} {sch : Schedule res.prog ep buckets labels}

variable (asm : Assembly clock res sch windows)

abbrev cp : Coupler clock.prog.Coord (Overlay.Rows clock windows) res.prog.Coord (Overlay.Rows res windows) :=
  ⟨fun side => (asm.upper side).block, asm.lower.block, asm.cap, asm.cap_ge, asm.rho,
    asm.tuneUpper, asm.tuneLower⟩

def scale := (asm.cp.slack_bound.choose + 1) / sch.tol

abbrev machine : Machine where
  sched := sch.pkg
  clock := clock
  client := res.prog
  buckets := buckets
  paint := sch.paint
  ClockRow := Overlay.Rows clock windows
  ResRow := Overlay.Rows res windows
  cp := asm.cp
  Piece := Fin count × Bool
  slope bucket side pos := asm.floors.piece bucket side pos 1 - asm.floors.piece bucket side pos 0
  offset bucket side pos := asm.floors.piece bucket side pos 0
  scale := asm.scale
  positive := div_pos (by linarith [asm.cp.slack_bound.choose_spec.1]) sch.positive

theorem floor_eq (bucket side time) : asm.machine.floor bucket side time = asm.floors.value bucket side time := by
  unfold Machine.floor Floors.value
  congr 1
  funext pos
  exact asm.floors.affine ..

theorem floor_bounds : asm.machine.Floors := by
  intro bucket side time ht
  rw [asm.floor_eq]
  exact ⟨asm.floors.lower .., asm.bounded _ _ _ ht⟩

theorem controlled : asm.machine.Controlled sch.tol := by
  apply asm.machine.controlled sch.positive _ asm.floor_bounds asm.cp.slack_bound.choose_spec.2
  change _ < asm.scale * sch.tol
  rw [scale, div_mul_cancel₀ _ sch.positive.ne']
  linarith

variable (idx : Fin count) (bucket : Fin buckets)

def phase (side : Bool) : Set ℝ :=
  if side then Icc (sch.phase idx bucket).lateStart (ep.right idx)
  else Icc (ep.left idx) (sch.phase idx bucket).earlyEnd

omit [NeZero count] in
theorem phase_sub (side : Bool) :
    phase (sch := sch) idx bucket side ⊆ Icc (ep.left idx) (ep.right idx) := by
  obtain ⟨hl, hr⟩ := sch.contained idx bucket
  have he := (sch.phase idx bucket).early
  have ho := (sch.phase idx bucket).ordered
  have hh := (sch.phase idx bucket).late
  cases side <;> simp only [phase, Bool.false_eq_true, ↓reduceIte] <;>
    apply Icc_subset_Icc <;> linarith

theorem phase_value (side : Bool) {time : ℝ} (ht : time ∈ phase (sch := sch) idx bucket side) :
    asm.machine.phaseValue bucket time = if side then 1 else 0 := by
  have hm := phase_sub idx bucket side ht
  rw [Machine.phaseValue, floor_eq, floor_eq, asm.floors.on_episode idx _ _ hm,
    asm.floors.on_episode idx _ _ hm]
  cases side
  · rw [max_eq_left ((sch.phase idx bucket).ramp_early ht.2 false),
      max_eq_left ((sch.phase idx bucket).ramp_early ht.2 true)]
    simp
  · rw [max_eq_right ((sch.phase idx bucket).ramp_late ht.1 false),
      max_eq_right ((sch.phase idx bucket).ramp_late ht.1 true)]
    simp [Phases.ramp]

variable {limit cost : ℕ}

theorem upper_transfer (side : Bool) (large : clock.prog.Large limit)
    (bound : CrossingBound (clock.region limit) 0 1 (2 * cost + 1)) (pos : Fin windows) :
    Transfer (asm.machine.region limit) (asm.machine.reading bucket) (phase (sch := sch) idx bucket side)
      (Windows.start pos) (Windows.stop pos) cost := by
  have aux : ∀ pt ∈ asm.machine.region limit, pt.1 ∈ phase (sch := sch) idx bucket side →
      asm.machine.reading bucket pt ∈ Icc (1/4) (3/4) →
      |asm.machine.reading bucket pt| ≤ asm.cap ∧ asm.machine.Active pt bucket ∧
      asm.machine.clockImage bucket side pt ∈ (asm.upper side).block.admissible clock.prog.viable limit := by
    intro pt hp ht hr
    have hx := Icc_subset_Icc (ep.positive idx).le (ep.interior idx).le (phase_sub idx bucket side ht)
    have hf := asm.machine.free_of_phase asm.floor_bounds hp.1 hx hr (asm.phase_value idx bucket side ht)
    exact ⟨asm.machine.time_bound asm.floor_bounds hp.1 hx _, asm.machine.clock_transfer large hp hf⟩
  apply (asm.upper side).transfer _ (asm.machine.continuous_reading bucket)
    (asm.machine.clockImage bucket side) (fun _ => rfl) _ _ bound pos
  · intro pt hp ht hr
    obtain ⟨hv, _, hh⟩ := aux pt hp ht hr
    exact ⟨hv, hh⟩
  · intro first hf last hl hm ht hr
    exact asm.machine.clock_mid hf.1 hl.1 (aux _ hm ht hr).2.1 side

theorem lower_transfer (large : res.prog.Large limit)
    (bound : CrossingBound (res.region limit) 0 1 (2 * cost + 1)) (pos : Fin windows) :
    Transfer (asm.machine.region limit) (asm.machine.reading bucket)
      (Icc (sch.phase idx bucket).bandLeft (sch.phase idx bucket).bandRight)
      (Windows.start pos) (Windows.stop pos) cost := by
  have aux : ∀ pt ∈ asm.machine.region limit,
      pt.1 ∈ Icc (sch.phase idx bucket).bandLeft (sch.phase idx bucket).bandRight →
      |asm.machine.reading bucket pt| ≤ asm.cap ∧ asm.machine.Active pt bucket ∧
      asm.machine.resource bucket pt ∈ asm.lower.block.admissible res.prog.viable limit := by
    intro pt hp ht
    have hc := sch.contained idx bucket
    have hx := Icc_subset_Icc ((ep.positive idx).trans hc.1).le (hc.2.trans (ep.interior idx)).le ht
    exact ⟨asm.machine.time_bound asm.floor_bounds hp.1 hx _,
      asm.machine.resource_transfer sch.positive asm.controlled large hp hx (sch.probe idx bucket _ ht)⟩
  apply asm.lower.transfer _ (asm.machine.continuous_reading bucket)
    (asm.machine.resource bucket) (fun _ => rfl) _ _ bound pos
  · intro pt hp ht _
    obtain ⟨hv, _, hh⟩ := aux pt hp ht
    exact ⟨hv, hh⟩
  · intro first hf last hl hm ht _
    exact asm.machine.resource_mid hf.1 hl.1 (aux _ hm ht).2.1

theorem active_bound {pt : asm.machine.Point} (hp : pt ∈ asm.machine.region limit)
    (ht : pt.1 = ep.left idx ∨ pt.1 = ep.right idx) :
    {bucket | asm.machine.Active pt bucket}.ncard ≤ 2 * labels * res.size := by
  have hx : pt.1 ∈ Icc (0 : ℝ) 1 := by
    have := ep.positive idx
    have := ep.width idx
    have := ep.interior idx
    rcases ht with hh | hh <;> constructor <;> linarith
  obtain ⟨hf, hs⟩ := asm.controlled pt hp.1 hx
  apply le_trans _ (sch.anchor idx _ ht (asm.machine.schedPt pt).2 hf)
  refine ncard_le_ncard ?_ (toFinite _)
  intro bucket ha
  obtain ⟨coord, row, hr, he⟩ := asm.machine.active_iff.mp ha
  exact ⟨coord, row, hs row hr, he⟩

theorem anchors (large : clock.prog.Large limit) (hb : 4 * labels * res.size < buckets)
    {first last : asm.machine.Point} (hf : first ∈ asm.machine.region limit)
    (hl : last ∈ asm.machine.region limit) (ht : first.1 = ep.left idx) (hu : last.1 = ep.right idx) :
    ∃ bucket, ∀ pos : Fin windows, Spans (asm.machine.reading bucket first)
      (asm.machine.reading bucket last) (Windows.start pos) (Windows.stop pos) := by
  let active := fun pt => {bucket | asm.machine.Active pt bucket}
  have hn : active first ∪ active last ≠ univ := by
    intro he
    have hh := (ncard_union_le (active first) (active last)).trans
      (Nat.add_le_add (asm.active_bound idx hf (Or.inl ht)) (asm.active_bound idx hl (Or.inr hu)))
    rw [he] at hh
    change (univ : Set (Fin buckets)).ncard ≤ _ at hh
    simp only [ncard_univ, Nat.card_fin] at hh
    nlinarith
  obtain ⟨bucket, hbucket⟩ := (ne_univ_iff_exists_notMem _).mp hn
  have hleft := (sch.contained idx bucket).1.trans (sch.phase idx bucket).early
  have hright := (sch.phase idx bucket).late.trans (sch.contained idx bucket).2
  have he := asm.phase_value idx bucket false (time := first.1) (by rw [ht]; exact ⟨le_rfl, hleft.le⟩)
  have he' := asm.phase_value idx bucket true (time := last.1) (by rw [hu]; exact ⟨hright.le, le_rfl⟩)
  have hl' := asm.machine.inactive_reading asm.floor_bounds large hf
    (by rw [ht]; exact ⟨(ep.positive idx).le, ((ep.width idx).trans (ep.interior idx)).le⟩)
    (fun hh => hbucket (Or.inl hh))
  have hr' := asm.machine.inactive_reading asm.floor_bounds large hl
    (by rw [hu]; exact ⟨((ep.positive idx).trans (ep.width idx)).le, (ep.interior idx).le⟩)
    (fun hh => hbucket (Or.inr hh))
  rw [he, abs_le] at hl'
  rw [he', abs_le] at hr'
  simp only [Bool.false_eq_true, ↓reduceIte] at hl' hr'
  refine ⟨bucket, fun pos => ⟨(min_le_left _ _).trans ?_, le_trans ?_ (le_max_right _ _)⟩⟩
  · linarith [Windows.start_gt pos, hl'.2]
  · linarith [Windows.stop_lt pos, hr'.1]

def driver (hc : clock.prog.Large limit) (hr : res.prog.Large limit)
    (hb : 4 * labels * res.size < buckets)
    (bc : CrossingBound (clock.region limit) 0 1 (2 * cost + 1))
    (br : CrossingBound (res.region limit) 0 1 (2 * cost + 1)) :
    Driver (asm.machine.region limit) (ep.left idx) (ep.right idx) buckets windows cost where
  phase := sch.phase idx
  contained := sch.contained idx
  read := asm.machine.reading
  continuous := asm.machine.continuous_reading
  work := Windows.work asm.lower.countPos
  anchors _ hf _ hl ht hu := asm.anchors idx hc hb hf hl ht hu
  early bucket pos := asm.upper_transfer idx bucket false hc bc pos
  late bucket pos := asm.upper_transfer idx bucket true hc bc pos
  band bucket pos := asm.lower_transfer idx bucket hr br pos

end Assembly
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Pruning
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

namespace Blocking

variable {Coord Row : Type} (block : Blocking Coord Row)

def Covers (keep : Set Row) : Prop :=
  ∀ coord, ∃ row ∈ keep, ∃ weight : ℝ, 0 < weight ∧ block.coeff row = weight • LinearMap.proj coord

def prune (keep : Set Row) (hc : block.Covers keep) : Blocking Coord keep where
  coeff row := block.coeff row
  slope row := block.slope row
  offset row := block.offset row
  monotone row := block.monotone row
  positive row := block.positive row
  individual coord := by
    obtain ⟨row, hr, hh⟩ := hc coord
    exact ⟨⟨row, hr⟩, hh⟩

end Blocking

namespace Driver

variable {Coord : Type} [Fintype Coord] {region sub : Set (Timed Coord)} {lo hi : ℝ}
  {buckets windows cost : ℕ}

def restrict (dr : Driver region lo hi buckets windows cost) (hw : lo ≤ hi)
    (hs : ∀ pt ∈ sub, pt.1 ∈ Icc lo hi → pt ∈ region) : Driver sub lo hi buckets windows cost := by
  have aux : ∀ read phase left right, phase ⊆ Icc lo hi → Transfer region read phase left right cost →
      Transfer sub read phase left right cost := by
    intro read phase left right hh ht path cuts a b hp hab hm he
    exact ht _ _ _ _ ⟨hp.continuous, fun _ hu => hs _ (hp.inside hu) (hh (hm hu)), hp.chord⟩ hab hm he
  refine ⟨dr.phase, dr.contained, dr.read, dr.continuous, dr.work, ?_, ?_, ?_, ?_⟩
  · intro first hf last hl he he'
    exact dr.anchors first (hs first hf (by rw [he]; exact left_mem_Icc.mpr hw))
      last (hs last hl (by rw [he']; exact right_mem_Icc.mpr hw)) he he'
  · intro bucket idx
    exact aux _ _ _ _ (Icc_subset_Icc le_rfl
      (((dr.phase bucket).ordered.trans (dr.phase bucket).late).trans (dr.contained bucket).2).le)
      (dr.early bucket idx)
  · intro bucket idx
    exact aux _ _ _ _ (Icc_subset_Icc
      (((dr.contained bucket).1.trans (dr.phase bucket).early).trans (dr.phase bucket).ordered).le le_rfl)
      (dr.late bucket idx)
  · intro bucket idx
    exact aux _ _ _ _ (Icc_subset_Icc (dr.contained bucket).1.le (dr.contained bucket).2.le)
      (dr.band bucket idx)

end Driver

namespace Assembly

variable {clock res : Package} {count buckets labels windows : ℕ} [NeZero count]
  {ep : Episodes count} {sch : Schedule res.prog ep buckets labels}
  (asm : Assembly clock res sch windows)

def copy (tr : asm.machine.Trip) (kind : Kind) : Prop :=
  match kind with
  | none => ∃ idx row, tr.2.2 = .inl (idx, row)
  | some side => ∃ idx row, tr.side side = some (.inl (idx, row))

def sparse (tr : asm.machine.Trip) : Prop := {kind | asm.copy tr kind}.Subsingleton

def keep : Set asm.machine.Row
  | .inl _ => True
  | .inr (.inl _) => True
  | .inr (.inr act) => asm.sparse act.2.1

theorem covers : asm.machine.block.Covers asm.keep := by
  rintro ⟨_ | ⟨bucket, side⟩, idx⟩
  · obtain ⟨row, val, hr, hv, he⟩ := sch.paint.ordinary idx
    refine ⟨.inl ⟨row, hr⟩, True.intro, val, hv, ?_⟩
    change (sch.pkg.block.coeff row).comp _ = _
    rw [he]; rfl
  · exact ⟨.inr (.inl (bucket, side, (0, false), idx)), True.intro, 1, one_pos, (one_smul _ _).symm⟩

def package : Package where
  prog := asm.machine.prog
  Row := asm.keep
  finiteRow := Fintype.ofFinite _
  block := asm.machine.block.prune asm.keep asm.covers

end Assembly
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Span
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

namespace Machine

variable (mach : Machine)

def schedSupport (act : mach.Action) :=
  ⋃ idx ∈ mach.cp.res.support act.2.1.2.2, mach.sched.block.support (mach.chosen act idx)

def clockSupport (act : mach.Action) (side : Bool) :=
  (act.2.1.side side).elim ∅ (mach.cp.clock side).support

end Machine

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Counting
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Assembly

variable {clock res : Package} {count buckets labels windows : ℕ} [NeZero count]
  {ep : Episodes count} {sch : Schedule res.prog ep buckets labels}
  (asm : Assembly clock res sch windows)

def smallUpper (clock : Package) (windows : ℕ) : Set (Option (Overlay.Rows clock windows)) :=
  insert none (range fun pos => some (Sum.inr pos))

def smallLower (res : Package) (windows : ℕ) : Set (Overlay.Rows res windows) := range Sum.inr

end OAI.Geometry.Hirsch.Assembly
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_DriverBudget
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

def Bank.Schedules (bank client : Bank) (count labels overhead span : ℕ) : Prop :=
  ∀ prog : Program, client.accepts prog → 0 < Fintype.card prog.Coord →
    ∀ buckets : ℕ, 0 < buckets → ∀ ep : Episodes count,
      ∃ sch : Schedule prog ep buckets labels,
        let mass := buckets * Fintype.card prog.Coord
        sch.pkg.Fits bank (overhead * mass) (overhead * count * mass ^ 3) span

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Reduction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Filter

namespace OAI.Geometry.Hirsch

def SchedulerTheorem : Prop :=
  ∀ degree rate : ℕ, ∃ base labels growth extra overhead : ℕ, 2 ≤ base ∧ 0 < labels ∧
    (2 * labels) ^ (growth * rate) ≤ base ∧ ∀ height : ℕ, 0 < height →
      let span := growth * height + extra
      ∃ bank : ℕ → Bank,
        (∀ idx ≤ degree, ∀ limit : ℕ, (bank idx).Tracer limit ((limit + 1) * (2 * labels) ^ span) span) ∧
        ∀ idx < degree, (bank idx).Schedules (bank (idx + 1)) (base ^ height) labels overhead span

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Samples
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Filter
open scoped Topology

namespace OAI.Geometry.Hirsch

abbrev Package.adjust (pkg : Package) (delta : pkg.Row → ℝ) : Package :=
  { pkg with block := { pkg.block with offset := pkg.block.offset + delta } }

abbrev Coloring.adjust {pkg client buckets} (paint : Coloring pkg client buckets)
    (delta : pkg.Row → ℝ) : Coloring (pkg.adjust delta) client buckets :=
  ⟨paint.color, paint.covered, paint.ordinary⟩

structure Samples (client : Program) {count : ℕ} (episodes : Episodes count) (buckets labels : ℕ) where
  pkg : Package
  paint : Coloring pkg client buckets
  time : Fin count → Fin buckets → ℝ
  interior : ∀ idx bucket, time idx bucket ∈ Ioo (episodes.left idx) (episodes.right idx)
  eps : ℝ
  positive : 0 < eps
  probe : ∀ delta : pkg.Row → ℝ, (∀ row, 0 ≤ delta row ∧ delta row < eps) →
    ∀ idx bucket, paint.VertexTest bucket ((pkg.block.slice (time idx bucket)).rhs + paint.vary true delta)
  anchor : ∀ idx pt, pt = episodes.left idx ∨ pt = episodes.right idx →
    paint.Anchor pt (2 * eps) (2 * labels * Fintype.card client.Coord)
  groupBound : ∀ bucket coord, (paint.group bucket coord).ncard ≤ 2 * labels
  spanBound : ∀ bucket (coords : Set client.Coord) (pick : client.Coord → pkg.Row),
    (∀ coord ∈ coords, pick coord ∈ paint.group bucket coord) →
      (pkg.prog.closure (⋃ coord ∈ coords, pkg.block.support (pick coord))).ncard ≤
        5 * (client.closure coords).ncard

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Forest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

structure Forest (Coord Choice : Type) (height : ℕ) where
  path : Coord → List (Coord × Choice)
  proper : ∀ idx parent opt tail, path idx = (parent, opt) :: tail → path parent = tail
  bounded : ∀ idx, (path idx).length ≤ height

namespace Forest

variable {Coord Choice : Type} {height : ℕ} (tree : Forest Coord Choice height)

def Live (usable : Set Coord) (pick : Coord → Choice) (path : List (Coord × Choice)) : Prop :=
  ∀ entry ∈ path, entry.1 ∉ usable ∧ pick entry.1 = entry.2

@[simp] theorem live_nil (usable : Set Coord) (pick : Coord → Choice) : Live usable pick [] := by
  simp [Live]

@[simp] theorem live_cons (usable : Set Coord) (pick : Coord → Choice) (idx opt tail) :
    Live usable pick ((idx, opt) :: tail) ↔ idx ∉ usable ∧ pick idx = opt ∧ Live usable pick tail := by
  simp [Live, and_assoc]

def Wins (usable : Set Coord) (pick : Coord → Choice) : Prop :=
  ∀ idx, Live usable pick (tree.path idx) → (tree.path idx).length = height → idx ∈ usable

def Viable (usable : Set Coord) : Prop := ∃ pick, tree.Wins usable pick

def past (path : List (Coord × Choice)) : Set Coord := {idx | ∃ opt, (idx, opt) ∈ path}

@[simp] theorem past_nil : past ([] : List (Coord × Choice)) = ∅ := by ext; simp [past]

@[simp] theorem past_cons (idx : Coord) (opt : Choice) (tail) :
    past ((idx, opt) :: tail) = insert idx (past tail) := by
  ext
  simp [past, exists_or]

def ancestors (idx : Coord) : Set Coord := insert idx (past (tree.path idx))

abbrev program [Fintype Coord] [Nonempty Choice] : Program where
  Coord := Coord
  viable := tree.Viable
  allViable := ⟨fun _ => Classical.arbitrary _, fun _ _ _ => mem_univ _⟩
  ancestors := tree.ancestors
  self_mem idx := mem_insert idx _

def Presents {prog : Program} (tree : Forest prog.Coord Choice height) : Prop :=
  prog.viable = tree.Viable ∧ prog.ancestors = tree.ancestors

variable {Index : Type} {coords : Index → Type} (seq : ∀ idx, Forest (coords idx) Choice height)

def tag (idx : Index) (entry : coords idx × Choice) : Sigma coords × Choice :=
  (⟨idx, entry.1⟩, entry.2)

def join : Forest (Sigma coords) Choice height where
  path idx := ((seq idx.1).path idx.2).map (tag idx.1)
  proper := by
    rintro ⟨idx, coord⟩ parent opt tail he
    cases hh : (seq idx).path coord with
    | nil => simp [hh] at he
    | cons entry rest =>
      obtain ⟨src, label⟩ := entry
      simp only [hh, List.map_cons, List.cons.injEq, tag, Prod.mk.injEq] at he
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
      exact congrArg (List.map (tag idx)) ((seq idx).proper _ _ _ _ hh)
  bounded idx := by simpa using (seq idx.1).bounded idx.2

theorem join_live (usable : Set (Sigma coords)) (pick : Sigma coords → Choice) (idx : Index) (coord) :
    Live usable pick ((join seq).path ⟨idx, coord⟩) ↔
      Live (Sigma.mk idx ⁻¹' usable) (pick ∘ Sigma.mk idx) ((seq idx).path coord) := by
  constructor
  · exact fun hh entry he => hh _ (List.mem_map.mpr ⟨entry, he, rfl⟩)
  · intro hh entry he
    obtain ⟨src, hs, rfl⟩ := List.mem_map.mp he
    exact hh src hs

theorem join_viable (usable : Set (Sigma coords)) :
    (join seq).Viable usable ↔ ∀ idx, (seq idx).Viable (Sigma.mk idx ⁻¹' usable) := by
  constructor
  · rintro ⟨pick, hp⟩ idx
    exact ⟨pick ∘ Sigma.mk idx, fun coord hh hl =>
      hp ⟨idx, coord⟩ ((join_live ..).mpr hh) (by simpa [join] using hl)⟩
  · intro hh
    choose pick hp using hh
    refine ⟨fun idx => pick idx.1 idx.2, ?_⟩
    rintro ⟨idx, coord⟩ hl he
    exact hp idx coord ((join_live ..).mp hl) (by simpa [join] using he)

theorem join_ancestors (idx : Index) (coord : coords idx) :
    (join seq).ancestors ⟨idx, coord⟩ = Sigma.mk idx '' (seq idx).ancestors coord := by
  rw [ancestors, ancestors, image_insert_eq]
  congr 1
  ext other
  simp only [past, mem_ofPred_eq, join, List.mem_map, mem_image]
  constructor
  · rintro ⟨opt, ⟨src, label⟩, hm, he⟩
    exact ⟨src, ⟨label, hm⟩, (Prod.mk.inj he).1⟩
  · rintro ⟨src, ⟨label, hm⟩, rfl⟩
    exact ⟨label, (src, label), hm, rfl⟩

def bank (Choice : Type) (height : ℕ) : Bank where
  accepts prog := ∃ tree : Forest prog.Coord Choice height, tree.Presents
  join := by
    intro Index inst seq hh
    choose tree ht using hh
    refine ⟨join tree, ?_, ?_⟩
    · funext usable
      apply propext
      rw [join_viable]
      exact forall_congr' fun idx => congrFun (ht idx).1 _ |>.to_iff
    · funext coord
      obtain ⟨idx, coord⟩ := coord
      rw [join_ancestors, ← (ht idx).2]

end Forest
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Forest

abbrev Word (Choice : Type) (height : ℕ) := {word : List Choice // word.length ≤ height}

namespace Word

variable {Choice : Type} {height : ℕ}

def code (word : Word Choice height) (idx : Fin height) := word.val[idx.val]?

theorem injective : Function.Injective (code (Choice := Choice) (height := height)) := by
  intro first last he
  apply Subtype.ext
  apply List.ext_getElem?
  intro idx
  by_cases hi : idx < height
  · exact congrFun he ⟨idx, hi⟩
  · rw [List.getElem?_eq_none (first.property.trans (le_of_not_gt hi)),
      List.getElem?_eq_none (last.property.trans (le_of_not_gt hi))]

instance instFinite [Finite Choice] : Finite (Word Choice height) := Finite.of_injective code injective
instance instFintypeOfFinite [Finite Choice] : Fintype (Word Choice height) := Fintype.ofFinite _

def route : (word : List Choice) → word.length ≤ height → List (Word Choice height × Choice)
  | [], _ => []
  | opt :: rest, hh => (⟨rest, by simpa using Nat.le_of_succ_le hh⟩, opt) ::
      route rest (by simpa using Nat.le_of_succ_le hh)

@[simp] theorem route_length (word : List Choice) (hh : word.length ≤ height) :
    (route word hh).length = word.length := by
  induction word <;> simp [route, *]

def tree (Choice : Type) (height : ℕ) : Forest (Word Choice height) Choice height where
  path word := route word.val word.property
  proper := by
    rintro ⟨_ | ⟨opt, rest⟩, hh⟩ parent label tail he
    · simp [route] at he
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := List.cons.inj he
      rfl
  bounded word := by simpa using word.property

end Word

end OAI.Geometry.Hirsch.Forest
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Projection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Forest

variable {I A J B : Type} {n : ℕ}

theorem induction_path (tree : Forest I A n) (P : I → Prop)
    (root : ∀ i, tree.path i = [] → P i)
    (step : ∀ i j a, tree.path i = (j,a) :: tree.path j → P j → P i) : ∀ i, P i := by
  suffices ∀ k i, (tree.path i).length = k → P i from fun i => this _ i rfl
  intro k
  induction k with
  | zero => exact fun i he => root i (List.length_eq_zero_iff.mp he)
  | succ k ih =>
    intro i he
    cases hp : tree.path i with
    | nil => simp [hp] at he
    | cons entry rest =>
      obtain ⟨j,a⟩ := entry
      rw [← tree.proper _ _ _ _ hp] at hp
      exact step _ _ _ hp (ih j (by simpa [hp] using he))

def push (m : ℕ) (entry : Option B) (rest : List B) : List B :=
  if rest.length < m then entry.toList ++ rest else rest

@[simp] theorem push_none (m : ℕ) (rest : List B) : push m none rest = rest := by
  simp [push]

def trace (m : ℕ) (f : A → Option B) : List A → List B
  | [] => []
  | a :: rest => push m (f a) (trace m f rest)

theorem trace_length (m : ℕ) (f : A → Option B) (l : List A) : (trace m f l).length ≤ m := by
  induction l with
  | nil => simp [trace]
  | cons a rest ih =>
    rw [trace, push]
    split
    · cases f a <;> simp_all
    · exact ih

theorem trace_parent (tree : Forest I A n) (m : ℕ) (f : I × A → Option B) :
    ∀ i b rest, trace m f (tree.path i) = b :: rest →
      ∃ j a, f (j,a) = some b ∧ trace m f (tree.path j) = rest := by
  apply tree.induction_path
  · intro i he; simp [he, trace]
  · intro i j a he ih b rest hb
    rw [he, trace, push] at hb
    split at hb
    · cases hf : f (j,a) with
      | none => exact ih _ _ (by simpa [hf] using hb)
      | some v =>
        obtain ⟨rfl,hr⟩ : v = b ∧ trace m f (tree.path j) = rest := by simpa [hf] using hb
        exact ⟨j,a,hf,hr⟩
    · exact ih _ _ hb

end OAI.Geometry.Hirsch.Forest
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Compiler
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Forest

abbrev Position (V : ℕ) := Bool × Fin V
abbrev Upgrade (V : ℕ) (A : Type) := Fin V ⊕ (Bool × Position V × A)
abbrev Port (I : Type) (B V : ℕ) := I × Option (Fin B) × Position V

variable {I A : Type} {B V h H : ℕ} (tree : Forest I (Upgrade V A) (h + 2*H))

def price : I × Upgrade V A → Option (I × Fin V)
  | (i, .inl label) => some (i,label)
  | (_, .inr _) => none

def changeBank (role : Option (Fin B)) : I × Upgrade V A → Option (Port I B V × A)
  | (_, .inl _) => none
  | (i, .inr (kind,pos,a)) => if kind = role.isSome then some ((i,role,pos),a) else none

theorem changeBank_parent {role : Option (Fin B)} {i : I} {opt : Upgrade V A}
    {j : Port I B V} {a : A} (he : changeBank role (i,opt) = some (j,a)) :
    j.1 = i ∧ j.2.1 = role ∧ opt = .inr (role.isSome,j.2.2,a) := by
  rcases opt with l | ⟨kind,pos,choice⟩
  · simp [changeBank] at he
  · simp only [changeBank] at he
    split at he
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
      simp_all
    · cases he

def physical : Forest I (Fin V) h where
  path i := trace h price (tree.path i)
  proper i j label rest he := by
    obtain ⟨p,opt,he,hr⟩ := tree.trace_parent h price _ _ _ he
    cases opt <;> simp [price] at he
    exact he.1 ▸ hr
  bounded _ := trace_length ..

def bankPath (i : I) (role : Option (Fin B)) := trace H (changeBank role) (tree.path i)

def compiled (B : ℕ) : Forest (Port I B V) A H where
  path x := tree.bankPath x.1 x.2.1
  proper x j a rest he := by
    obtain ⟨p,opt,he,hr⟩ := tree.trace_parent H (changeBank x.2.1) _ _ _ he
    obtain ⟨hj,hr',_⟩ := changeBank_parent he
    rw [hj, hr']
    exact hr
  bounded _ := trace_length ..

def Ready (usable : Set (Port I B V)) (b : Fin B) (i : I) : Prop :=
  ∀ pos, (i,none,pos) ∈ usable ∧ (i,some b,pos) ∈ usable

def Descent (phys : Forest I (Fin V) h) (usable : Set (Port I B V)) (b : Fin B)
    (represented : Set I) : Prop :=
  ∃ good : List (I × Fin V) → Prop, good [] ∧ ∀ i, good (phys.path i) →
    Ready usable b i → i ∉ represented →
    (phys.path i).length < h ∧ ∃ label, good ((i,label) :: phys.path i)

end OAI.Geometry.Hirsch.Forest
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Footprint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Forest

variable {I A J : Type} {B V h H : ℕ}

theorem union_bound [Finite I] [Finite J] (s : Set I) (f : I → Set J) (k : ℕ)
    (hh : ∀ i ∈ s, (f i).ncard ≤ k) : (⋃ i ∈ s, f i).ncard ≤ k * s.ncard := by
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert i s hi hs ih =>
    rw [biUnion_insert, ncard_insert_of_notMem hi, mul_add, mul_one, add_comm]
    exact (ncard_union_le ..).trans (Nat.add_le_add (hh i (mem_insert ..))
      (ih (fun j hj => hh j (mem_insert_of_mem _ hj))))

def keys (B : ℕ) (entry : I × Fin V) : Set (Port I B V) :=
  {(entry.1,none,false,entry.2), (entry.1,none,true,entry.2)}

def prices (phys : Forest I (Fin V) h) (B : ℕ) (i : I) : Set (Port I B V) :=
  ⋃ e ∈ {e | e ∈ phys.path i}, keys B e

def roles (b d : Fin B) : Set (Option (Fin B)) := {none,some b,some d}

def Footprint (phys : Forest I (Fin V) h) (b d : Fin B) (i : I) (k : ℕ)
    (s : Set (Port I B V)) : Prop :=
  ∃ direct : Set (Port I B V), direct.ncard ≤ k ∧
    (∀ x ∈ direct, x.1 = i ∧ x.2.1 ∈ roles b d) ∧ s ⊆ direct ∪ phys.prices B i

def fee (b d : Fin B) : I × Upgrade V A → Set (Port I B V)
  | (i,.inl label) => keys B (i,label)
  | (i,.inr (false,pos,_)) => {(i,none,pos)}
  | (i,.inr (true,pos,_)) => {(i,some b,pos),(i,some d,pos)}

variable (tree : Forest I (Upgrade V A) (h+2*H))

def charge (b d : Fin B) (i : I) := (tree.path i).head?.elim ∅ (fee b d)

def tolls (b d : Fin B) (i : I) := ⋃ j ∈ tree.ancestors i, tree.charge b d j

end OAI.Geometry.Hirsch.Forest
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Modules
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Forest

variable {client : Program} {A : Type} [Nonempty A] {B V h H N : ℕ}
  (tree : Forest client.Coord (Upgrade V A) (h + 2*H))

abbrev device {Row : Type} [Fintype Row] (block : Blocking (Port client.Coord B V) Row) : Package where
  prog := (tree.compiled B).program
  Row := Row
  block := block

structure Modules (ep : Episodes N) (B overhead : ℕ) where
  Row : Type
  [finiteRow : Fintype Row]
  block : Blocking (Port client.Coord B V) Row
  paint : Coloring (tree.device block) client B
  time : Fin N → Fin B → ℝ
  interior : ∀ idx b, time idx b ∈ Ioo (ep.left idx) (ep.right idx)
  eps : ℝ
  positive : 0 < eps
  probe : ∀ delta : Row → ℝ, (∀ row, 0 ≤ delta row ∧ delta row < eps) →
    ∀ idx b usable,
      let sys := block.restriction usable ((block.slice (time idx b)).rhs + paint.vary true delta)
      ∀ pt ∈ sys.body.extremePoints ℝ,
        tree.physical.Descent usable b (paint.represented b (Subtype.val '' sys.active pt))
  anchor : ∀ idx pt, pt = ep.left idx ∨ pt = ep.right idx →
    paint.Anchor pt (2 * eps) (2 * V * Fintype.card client.Coord)
  groupBound : ∀ b i, (paint.group b i).ncard ≤ 2 * V
  red : ∀ b i row, row ∈ paint.group b i → tree.physical.Footprint b b i 3 (block.support row)
  support : ∀ row, ∃ b d i, tree.physical.Footprint b d i (6*V) (block.support row)
  rows : Fintype.card Row ≤ overhead * N * (B * Fintype.card client.Coord)^3

attribute [instance] Modules.finiteRow

def ModuleTheorem : Prop :=
  ∀ rate : ℕ, ∃ L V overhead : ℕ, 2 ≤ L ∧ 0 < V ∧ (2*V)^rate ≤ L ∧ 4*V ≤ overhead ∧
    ∀ (h H : ℕ), 0 < h → ∀ (A : Type) [Nonempty A] (prog : Program)
      (tree : Forest prog.Coord (Upgrade V A) (h+2*H)), 0 < Fintype.card prog.Coord →
      ∀ B, 0 < B → ∀ ep : Episodes (L^h), Nonempty (tree.Modules ep B overhead)

end OAI.Geometry.Hirsch.Forest
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Signatures
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.Geometry.Hirsch.Forest

structure Signature where
  Choice : Type
  [finite : Fintype Choice]
  [inhabited : Nonempty Choice]
  height : ℕ

attribute [instance] Signature.finite Signature.inhabited

namespace Signature

variable (V h : ℕ) [NeZero V]

def tower : ℕ → Signature
  | 0 => { Choice := Unit, height := 0 }
  | k+1 => { Choice := Upgrade V (tower k).Choice, height := h + 2*(tower k).height }

def growth (k : ℕ) := (3*k+2)*2^k

def banks (k : ℕ) := bank (tower V h k).Choice (tower V h k).height

end Signature

end OAI.Geometry.Hirsch.Forest
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_StateVertex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Filter
open scoped Topology

namespace OAI.Geometry.Hirsch

namespace System

variable {E R : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype R] (sys : System E R)

theorem nearby_vertices {eps : ℝ} (he : 0 < eps) :
    ∀ᶠ rhs in 𝓝 sys.rhs, ∀ x ∈ (sys.assign rhs).body.extremePoints ℝ,
      ∃ y ∈ sys.body.extremePoints ℝ, (sys.assign rhs).active x ⊆ sys.active y ∧ dist x y < eps := by
  have near : ∀ᶠ rhs in 𝓝 sys.rhs, ∀ rows : Set R, sys.directions rows = ⊥ →
      ∀ x y, rows ⊆ (sys.assign rhs).active x → rows ⊆ sys.active y → dist x y < eps := by
    apply eventually_all.mpr
    intro rows
    by_cases hd : sys.directions rows = ⊥
    swap
    · exact Eventually.of_forall (fun _ hh => (hd hh).elim)
    obtain ⟨solve,hs⟩ := sys.determining rows hd
    filter_upwards [solve.continuous_of_finiteDimensional.continuousAt.eventually
      (Metric.ball_mem_nhds (solve sys.rhs) he)] with rhs hh _ x y hx hy
    rwa [← hs rhs x hx, ← hs sys.rhs y hy]
  filter_upwards [near,sys.stable_patterns sys.rhs] with rhs hn hh x hx
  let rows := (sys.assign rhs).active x
  have hd : sys.directions rows = ⊥ := (vertex_iff hx.1).mp hx
  obtain ⟨y,hy,ha⟩ := hh rows hd ⟨x,hx.1,Subset.rfl⟩
  refine ⟨y,(vertex_iff hy).mpr ?_,ha,hn rows hd x y Subset.rfl ha⟩
  apply le_bot_iff.mp
  intro dir hv
  rw [← hd]
  exact (mem_directions _).mpr fun row hr => (mem_directions _).mp hv row (ha hr)

end System

namespace Layer

variable {V : ℕ}

abbrev Values (V : ℕ) := Vec (Fin V)

def dot (c : Values V) : Values V →ₗ[ℝ] ℝ where
  toFun z := ∑ l, c l * z l
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum, mul_left_comm]

def region (cuts : Finset (Values V)) : System (Values V) (Fin V ⊕ ↥cuts) where
  normal := Sum.elim LinearMap.proj (fun c => dot c.val)
  rhs := Sum.elim (fun _ => 0) (fun _ => 1)

theorem mem_region {cuts : Finset (Values V)} {x : Values V} :
    x ∈ (region cuts).body ↔ (∀ l, 0 ≤ x l) ∧ ∀ c ∈ cuts, 1 ≤ dot c x := by
  exact ⟨fun hx => ⟨fun l => hx (.inl l),fun c hc => hx (.inr ⟨c,hc⟩)⟩,
    fun ⟨hl,hc⟩ row => by cases row with
      | inl l => exact hl l
      | inr c => exact hc _ c.property⟩

def Pinned (cuts : Finset (Values V)) (x : Values V) (tol : ℝ) : Prop :=
  ∀ dir : Values V, (∀ l, x l ≤ tol → dir l = 0) →
    (∀ c ∈ cuts, dot c x = 1 → dot c dir = 0) → dir = 0

theorem pinned_vertex (cuts : Finset (Values V)) {eps : ℝ} (he : 0 < eps) :
    ∃ tau > 0, ∀ tol ≤ tau, ∀ x ∈ (region cuts).body, Pinned cuts x tol →
      ∃ y ∈ (region cuts).body.extremePoints ℝ,
        (∀ l, x l ≤ tol → y l = 0) ∧ ∀ l, y l = 0 → x l < eps := by
  classical
  let sys := region cuts
  obtain ⟨rad,hr,hn⟩ := Metric.eventually_nhds_iff.mp (sys.nearby_vertices he)
  refine ⟨rad/2,half_pos hr,fun tol ht x hx hp => ?_⟩
  let rhs : Fin V ⊕ ↥cuts → ℝ := Sum.elim (fun l => if x l ≤ tol then x l else 0) (fun _ => 1)
  have close : dist rhs sys.rhs < rad := by
    apply (dist_pi_lt_iff hr).mpr
    rintro (l | c)
    · change dist (if x l ≤ tol then x l else 0) 0 < rad
      split
      · rw [Real.dist_eq,sub_zero,abs_of_nonneg ((mem_region.mp hx).1 l)]
        linarith
      · simpa
    · change dist (1 : ℝ) 1 < rad
      simpa
  let raised := sys.assign rhs
  have feas : x ∈ raised.body := by
    rintro (l | c)
    · change (if x l ≤ tol then x l else 0) ≤ x l
      split
      · rfl
      · exact hx (.inl l)
    · exact hx (.inr c)
  have small : ∀ l, x l ≤ tol → Sum.inl l ∈ raised.active x := by
    intro l hl
    change x l = if x l ≤ tol then x l else 0
    simp [hl]
  have vert : x ∈ raised.body.extremePoints ℝ := by
    apply (System.vertex_iff feas).mpr
    apply le_bot_iff.mp
    intro dir hd
    have hh := (raised.mem_directions).mp hd
    exact hp dir (fun l hl => hh _ (small l hl)) (fun c hc he => hh (.inr ⟨c,hc⟩) he)
  obtain ⟨y,hy,ha,hd⟩ := hn close x vert
  refine ⟨y,hy,fun l hl => ha (small l hl),fun l hl => ?_⟩
  have hh := (dist_pi_lt_iff he).mp hd l
  simpa [Real.dist_eq,hl,abs_of_nonneg ((mem_region.mp hx).1 l)] using hh

end Layer
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Dilation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

variable {V : ℕ}

def replace (M : ℝ) (c : Values V) (mask : Fin V → Bool) : Values V :=
  fun l => if mask l then M else c l

def dilation (M : ℝ) (z : Values V) := 1 + M * ∑ l, max (-z l) 0

def scaled (M : ℝ) (z : Values V) : Values V := fun l => max (z l) 0 / dilation M z

def Expanded (cuts : Finset (Values V)) (M : ℝ) (z : Values V) : Prop :=
  ∀ c ∈ cuts, ∀ mask, 1 ≤ dot (replace M c mask) z

variable {M : ℝ} {c z : Values V}

theorem dilation_one (hm : 0 ≤ M) (z : Values V) : 1 ≤ dilation M z := by
  unfold dilation
  exact le_add_of_nonneg_right (mul_nonneg hm (Finset.sum_nonneg fun _ _ => le_max_right ..))

theorem scaled_eq (hm : 0 ≤ M) (z : Values V) (l : Fin V) :
    scaled M z l * dilation M z = max (z l) 0 :=
  div_mul_cancel₀ _ (zero_lt_one.trans_le (dilation_one hm z)).ne'

theorem scaled_nonneg (hm : 0 ≤ M) (z : Values V) (l : Fin V) : 0 ≤ scaled M z l :=
  div_nonneg (le_max_right ..) (zero_le_one.trans (dilation_one hm z))

def minimum (M : ℝ) (c z : Values V) (l : Fin V) := c l * max (z l) 0 - M * max (-z l) 0

theorem sum_minimum (hm : 0 ≤ M) (c z : Values V) :
    ∑ l, minimum M c z l = (dot c (scaled M z) - 1) * dilation M z + 1 := by
  have he : dot c (scaled M z) * dilation M z = ∑ l, c l * max (z l) 0 := by
    change (∑ l, c l * scaled M z l) * _ = _
    rw [Finset.sum_mul]
    simp only [mul_assoc,scaled_eq hm]
  rw [sub_mul,he,one_mul]
  simp only [minimum,dilation,Finset.sum_sub_distrib,Finset.mul_sum]
  ring

theorem minimum_le (hc : ∀ l, c l ≤ M) (mask : Fin V → Bool) (l : Fin V) :
    minimum M c z l ≤ replace M c mask l * z l := by
  unfold minimum replace
  rcases le_total 0 (z l) with hh | hh
  · rw [max_eq_left hh,max_eq_right (neg_nonpos.mpr hh),mul_zero,sub_zero]
    exact mul_le_mul_of_nonneg_right (by split <;> simp [hc]) hh
  · rw [max_eq_right hh,max_eq_left (neg_nonneg.mpr hh),mul_zero,zero_sub,mul_neg,neg_neg]
    exact mul_le_mul_of_nonpos_right (by split <;> simp [hc]) hh

theorem minimum_attained (M : ℝ) (c z : Values V) :
    ∃ mask, dot (replace M c mask) z = ∑ l, minimum M c z l := by
  refine ⟨fun l => decide (z l < 0),?_⟩
  change (∑ l, replace M c _ l * z l) = _
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hh : z l < 0
  · simp [replace,minimum,hh,hh.le]
  · simp [replace,minimum,hh,le_of_not_gt hh]

theorem expanded_iff {cuts : Finset (Values V)} (hm : 0 ≤ M) (hc : ∀ c ∈ cuts, ∀ l, c l ≤ M) :
    Expanded cuts M z ↔ scaled M z ∈ (region cuts).body := by
  have hd := zero_lt_one.trans_le (dilation_one hm z)
  rw [mem_region]
  constructor
  · intro hh
    refine ⟨scaled_nonneg hm z,fun c h => ?_⟩
    obtain ⟨mask,he⟩ := minimum_attained M c z
    have hv := hh c h mask
    rw [he,sum_minimum hm] at hv
    nlinarith
  · intro hh c h mask
    have hs : ∑ l, minimum M c z l ≤ dot (replace M c mask) z :=
      Finset.sum_le_sum fun l _ => minimum_le (hc c h) mask l
    rw [sum_minimum hm] at hs
    nlinarith [hh.2 c h]

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Tournament
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

structure Arena (X : Type) (k : ℕ) where
  beats : X → X → Prop
  asym : ∀ a b, beats a b → ¬ beats b a
  dominate : ∀ s : Set X, s.ncard ≤ k → ∃ a ∉ s, ∀ b ∈ s, beats a b

abbrev Name (k : ℕ) := Fin ((k+1)*k+1)
abbrev Player (k : ℕ) := Name k × {s : Set (Name k) // s.ncard ≤ k}

instance instFintypePlayer (k : ℕ) : Fintype (Player k) := Fintype.ofFinite _
instance instNonemptyPlayer (k : ℕ) : Nonempty (Player k) := ⟨(⟨0,by omega⟩,⟨∅,by simp⟩)⟩

def arena (k : ℕ) : Arena (Player k) k where
  beats a b := b.1 ∈ a.2.val ∧ a.1 ∉ b.2.val
  asym _ _ h h' := h.2 h'.1
  dominate s hs := by
    let targets := Prod.fst '' s
    let taken := ⋃ a ∈ s, insert a.1 a.2.val
    have ht : taken.ncard ≤ (k+1)*k :=
      (Forest.union_bound s _ (k+1) (fun a _ =>
        (ncard_insert_le ..).trans (Nat.add_le_add_right a.2.property 1))).trans
          (Nat.mul_le_mul_left _ hs)
    have hf : ∃ i, i ∉ taken := by
      by_contra! hn
      have he : taken = univ := eq_univ_of_forall hn
      simp [he,Name] at ht
    obtain ⟨i,hi⟩ := hf
    let a : Player k := (i,⟨targets,(ncard_image_le (s := s) (f := Prod.fst)).trans hs⟩)
    refine ⟨a, fun ha => hi (mem_iUnion₂.mpr ⟨a,ha,mem_insert ..⟩),fun b hb => ?_⟩
    exact ⟨⟨b,hb,rfl⟩,fun hh => hi (mem_iUnion₂.mpr ⟨b,hb,mem_insert_of_mem _ hh⟩)⟩

namespace Arena

variable {X : Type} {k : ℕ} (game : Arena X k)

def before (a b : X) := a ≠ b ∧ ¬ game.beats b a

end Arena

def score {X : Type} (q : ℝ) (u : X → ℝ) : List X → ℝ
  | [] => 0
  | x :: l => u x + q * score q u l

variable {X : Type} {q K delta : ℝ} {u : X → ℝ}

theorem score_pos (hq : 0 < q) {l : List X} (hn : l ≠ []) (hu : ∀ x ∈ l, 0 < u x) :
    0 < score q u l := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    have hx := hu x (by simp)
    by_cases he : l = []
    · simpa [score,he]
    · exact add_pos hx (mul_pos hq (ih he (fun y hy => hu y (List.mem_cons_of_mem _ hy))))

theorem score_le (hq : 0 ≤ q) (hh : q ≤ 1/2) (hk : 0 ≤ K) (hu : ∀ x, u x ≤ K) (l : List X) :
    score q u l ≤ 2*K := by
  induction l with
  | nil => simp [score,hk]
  | cons x l ih =>
    rw [score]
    linarith [hu x,mul_le_mul_of_nonneg_left ih hq,mul_le_mul_of_nonneg_right hh hk]

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Contest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

variable {X : Type} {q K : ℝ}

def tally (q : ℝ) (l : List X) : Vec X →ₗ[ℝ] ℝ where
  toFun u := score q u l
  map_add' x y := by induction l <;> simp [score, *] <;> ring
  map_smul' a x := by induction l <;> simp [score, *] <;> ring

theorem score_mono (hq : 0 ≤ q) {u v : Vec X} (h : u ≤ v) (l : List X) :
    score q u l ≤ score q v l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact add_le_add (h a) (mul_le_mul_of_nonneg_left ih hq)

theorem score_zero {u : Vec X} {l : List X} (hz : ∀ x ∈ l, u x = 0) : score q u l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [score,hz a (by simp),ih (fun x hx => hz x (List.mem_cons_of_mem _ hx)),mul_zero,add_zero]

theorem score_bound (hq : 0 < q) (hh : q ≤ 1/2) (hk : 0 ≤ K) (n : ℕ) (C : ℝ) :
    ∃ D > 0, ∀ (u : Vec X), (∀ x, u x ≤ K) → ∀ l : List X, l.length = n →
      -C ≤ score q u l → ∀ x ∈ l, -D ≤ u x := by
  induction n generalizing C with
  | zero => exact ⟨1,one_pos,fun _ _ l he => by simp [List.length_eq_zero_iff.mp he]⟩
  | succ n ih =>
    obtain ⟨D,hd,hD⟩ := ih ((C+K)/q)
    refine ⟨max D (C+2*q*K),hd.trans_le (le_max_left ..),fun u hu l he hs x hx => ?_⟩
    cases l with
    | nil => simp at he
    | cons a l =>
      rw [score] at hs
      rcases List.mem_cons.mp hx with rfl | hx
      · linarith [mul_le_mul_of_nonneg_left (score_le hq.le hh hk hu l) hq.le,le_max_right D (C+2*q*K)]
      · have ht : -((C+K)/q) ≤ score q u l := by
          rw [← neg_div,div_le_iff₀ hq]
          linarith [hu a]
        exact (neg_le_neg (le_max_left ..)).trans (hD u hu l (by simpa using he) ht x hx)

structure Bundles (L V : ℕ) where
  r : ℕ
  X : Type
  [finite : Fintype X]
  idx : Type
  [indices : Fintype idx]
  game : Arena X (2^r)
  label : Fin L → idx → X → Fin V
  unique : ∀ s i j a b, label s i a = label s j b → i = j ∧ a = b

attribute [instance] Bundles.finite Bundles.indices

namespace Bundles

variable {L V : ℕ} (code : Bundles L V)

abbrev Chain := {w : Forest.Word code.X (code.r+1) //
  w.val.length = code.r+1 ∧ w.val.Pairwise code.game.before}

instance instFintypeChain : Fintype code.Chain := Fintype.ofFinite _

abbrev Contest := Fin L × code.idx × code.Chain

def member (e : code.Contest) (l : Fin V) := ∃ a ∈ e.2.2.val.val, code.label e.1 e.2.1 a = l

def bid (q : ℝ) (e : code.Contest) : Values V →ₗ[ℝ] ℝ :=
  (tally q e.2.2.val.val).comp (LinearMap.funLeft ℝ ℝ (code.label e.1 e.2.1))

theorem bid_mono (hq : 0 ≤ q) (e : code.Contest) : Monotone (code.bid q e) :=
  fun _ _ hh => score_mono hq (fun a => hh (code.label e.1 e.2.1 a)) _

theorem bid_pos (hq : 0 < q) (e : code.Contest) : 0 < code.bid q e 1 :=
  score_pos hq (by intro he; have := e.2.2.property.1; simp [he] at this) (fun _ _ => one_pos)

theorem bid_zero {u : Values V} {e : code.Contest} (hz : ∀ l, code.member e l → u l = 0) :
    code.bid q e u = 0 := score_zero (fun a ha => hz _ ⟨a,ha,rfl⟩)

def Identifies (s : Fin L) (y : Values V) : Prop :=
  (∃ i, ∀ a, y (code.label s i a) = 0) ∧
  ∀ e : code.Contest, e.1 ≠ s → ∃ l, code.member e l ∧ y l ≠ 0

theorem tight_bound (hq : 0 < q) (hh : q ≤ 1/2) (hk : 0 ≤ K) :
    ∃ D > 0, ∀ (e : code.Contest) (u : Values V), (∀ l, u l ≤ K) →
      code.bid q e u = 0 → ∀ l, code.member e l → -D ≤ u l := by
  obtain ⟨D,hd,hh⟩ := score_bound (X := code.X) hq hh hk (code.r+1) 0
  refine ⟨D,hd,fun e u hu he l ⟨a,ha,hl⟩ => ?_⟩
  rw [← hl]
  exact hh _ (fun x => hu (code.label e.1 e.2.1 x)) _ e.2.2.property.1
    (show -(0 : ℝ) ≤ code.bid q e u by simp [he]) _ ha

end Bundles
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Prices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

variable {L V : ℕ}

structure Parameters (code : Bundles L V) where
  M : ℝ
  sigma : ℝ
  mu : ℝ
  eps : ℝ
  lam : ℝ
  delta : ℝ
  K : ℝ
  upper : ℝ
  lower : ℝ
  q : ℝ
  tau : ℝ
  Mpos : 0 < M
  sigpos : 0 < sigma
  mupos : 0 < mu
  epos : 0 < eps
  lpos : 0 < lam
  lsmall : lam ≤ delta/4
  Kpos : 0 < K
  upos : 0 < upper
  qpos : 0 < q
  qhalf : q ≤ 1/2
  qsmall : q*(2*upper) ≤ delta/2
  floorSmall : eps*lam/4 ≤ mu
  priceSmall : K*eps < 2*mu
  small : mu ≤ tau
  tight : ∀ (e : code.Contest) (u : Values V), (∀ l, u l ≤ upper) →
    code.bid q e u = 0 → ∀ l, code.member e l → -lower ≤ u l

variable {code : Bundles L V} (par : Parameters code)

structure SampleData where
  cuts : Finset (Values V)
  site : Fin L
  child : ℝ
  offset : Fin L → ℝ
  shift : ℝ
  shiftPos : 0 ≤ shift
  shiftSmall : par.M * (V * shift) ≤ 1
  current : -par.delta ≤ offset site + child ∧ offset site + child ≤ -par.delta/2
  range : ∀ s, 0 < offset s + par.K ∧ offset s + par.K ≤ par.upper
  lowPrice : par.eps * (par.lam/4-child) + 3*par.mu ≤ par.tau
  tightPrice : ∀ s, par.eps * (offset s + par.lower) + 3*par.mu ≤ par.tau
  bounded : ∀ c ∈ cuts, ∀ l, c l ≤ par.M
  identifies : ∀ y ∈ (region cuts).body.extremePoints ℝ, code.Identifies site y
  near : ∀ x ∈ (region cuts).body, Pinned cuts x par.tau →
    ∃ y ∈ (region cuts).body.extremePoints ℝ,
      (∀ l, x l ≤ par.tau → y l = 0) ∧ ∀ l, y l = 0 → x l < par.sigma/2

namespace SampleData

variable {par} (data : SampleData par)

def cost (p : Values V) (l : Fin V) := p l / par.eps + data.child

def u (p : Values V) (s : Fin L) (l : Fin V) := data.offset s - p l / par.eps

def Locked (p : Values V) (l : Fin V) : Prop :=
  ∃ e, code.member e l ∧ code.bid par.q e (data.u p e.1) = 0

structure Prices (z p : Values V) : Prop where
  lower : ∀ l, -data.shift ≤ z l
  coarse : Expanded data.cuts par.M z
  floor : ∀ l, -(par.K*par.eps) ≤ p l
  link : ∀ l, z l - 3*par.mu ≤ p l
  contests : ∀ e, code.bid par.q e (data.u p e.1) ≤ 0

structure Rigid (z p : Values V) : Prop where
  pin : ∀ dir : Values V, (∀ l, z l ≤ par.mu → dir l = 0) →
    (∀ l, data.cost p l ≤ par.lam/4 → dir l = 0) →
    (∀ l, data.Locked p l → dir l = 0) →
    (∀ c ∈ data.cuts, ∀ mask, dot (replace par.M c mask) z = 1 → dot (replace par.M c mask) dir = 0) →
    dir = 0
  first : ∀ l, z l < par.sigma → z l ≤ par.mu
  second : ∀ l, -(3*par.lam/4) < data.cost p l → par.lam < data.cost p l
  price : ∀ l, z l ≤ par.mu → par.lam < data.cost p l → data.Locked p l

end SampleData
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Motions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.Geometry.Hirsch.Layer.SampleData

variable {L V : ℕ} {code : Bundles L V} {par : Parameters code}
  (data : SampleData par) (z p : Values V)

structure Motion (w v f g : Values V) : Prop where
  first : ∀ l, z l ≤ par.mu → w l = 0 ∧ f l = 0
  coarse : ∀ c ∈ data.cuts, ∀ mask, dot (replace par.M c mask) z = 1 → dot (replace par.M c mask) w = 0
  second : ∀ l, data.cost p l ≤ -(3*par.lam/4) → g l = 0
  low : ∀ l, data.cost p l ≤ par.lam/4 → v l = 0
  locked : ∀ l, data.Locked p l → v l = 0
  priceLink : ∀ l, p l = z l - 3*par.mu → v l = w l
  firstLink : ∀ l, par.sigma ≤ z l → f l = 0
  secondLink : ∀ l, par.lam < data.cost p l → g l = 0

def Fixed : Prop :=
  ∀ w v f g, data.Motion z p w v f g → w = 0 ∧ v = 0 ∧ f = 0 ∧ g = 0

variable {data z p}

theorem Motion.floor {w v f g} (hm : data.Motion z p w v f g) (l : Fin V)
    (he : p l = -(par.K*par.eps)) : v l = 0 := by
  apply hm.low
  unfold cost
  rw [he,← neg_mul,mul_div_cancel_right₀ _ par.epos.ne']
  linarith [data.current.2,(data.range data.site).1,par.lpos,par.lsmall]

theorem Motion.contest {w v f g} (hm : data.Motion z p w v f g) (e : code.Contest)
    (he : code.bid par.q e (data.u p e.1) = 0) : code.bid par.q e v = 0 :=
  code.bid_zero fun l hl => hm.locked l ⟨e,hl,he⟩

end OAI.Geometry.Hirsch.Layer.SampleData
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Route
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Forest

variable {I A : Type} {h : ℕ} (tree : Forest I A h)

def depth (i : I) := (tree.path i).length

def node (i : I) : ℕ → I
  | 0 => i
  | k+1 => ((tree.path i)[k]?).elim i Prod.fst

theorem node_next (i : I) {k : ℕ} (hk : k < tree.depth i) :
    tree.node i (k+1) = (tree.path i)[k].1 := by
  rw [node,List.getElem?_eq_getElem hk]
  rfl

theorem path_node (i : I) {k : ℕ} (hk : k ≤ tree.depth i) :
    tree.path (tree.node i k) = (tree.path i).drop k := by
  induction k with
  | zero => simp [node]
  | succ k ih =>
    have ht := ih (by omega)
    have hl : k < (tree.path i).length := hk
    rw [List.drop_eq_getElem_cons hl] at ht
    rw [node_next tree i hk]
    exact tree.proper _ _ (tree.path i)[k].2 _ ht

theorem depth_node (i : I) {k : ℕ} (hk : k ≤ tree.depth i) :
    tree.depth (tree.node i k) = tree.depth i - k := by simp [depth,path_node tree i hk]

theorem step_node (i : I) {k : ℕ} (hk : k < tree.depth i) :
    tree.path (tree.node i k) = (tree.node i (k+1),(tree.path i)[k].2) ::
      tree.path (tree.node i (k+1)) := by
  rw [path_node tree i hk.le,path_node tree i hk,node_next tree i hk]
  exact List.drop_eq_getElem_cons hk

end OAI.Geometry.Hirsch.Forest
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Propagation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

variable {I : Type} {L V h B : ℕ} {code : Bundles L V}

def Parameters.allow (par : Parameters code) := par.eps * par.lam / 4

theorem Parameters.allow_pos (par : Parameters code) : 0 < par.allow :=
  div_pos (mul_pos par.epos par.lpos) (by norm_num)

theorem Parameters.dpos (par : Parameters code) : 0 < par.delta := by linarith [par.lpos,par.lsmall]

structure Network (tree : Forest I (Fin V) h) (code : Bundles L V) where
  par : I → Parameters code
  cost : I → Values V
  size : I → ℝ
  positive : ∀ i, 0 < size i
  internal : ∀ i, tree.depth i < h → size i = (par i).allow
  margin : ∀ i j l, tree.path i = (j,l) :: tree.path j → 10 * (par j).delta < size i

namespace Network

variable {tree : Forest I (Fin V) h} (net : Network tree code)

def Good (path : List (I × Fin V)) : Prop :=
  ∀ e ∈ path, -(net.par e.1).delta ≤ net.cost e.1 e.2 ∧ net.cost e.1 e.2 < 0

theorem parent_bound {i j l} (he : tree.path i = (j,l) :: tree.path j) : tree.depth j < h := by
  simpa [Forest.depth,he] using tree.bounded i

structure Track (i : I) (B : ℕ) where
  val : ℕ → Fin B → ℝ
  gap : ℕ → ℝ
  red : Fin B → ℝ
  raised : ∀ b, red b ≤ net.size (tree.node i (tree.depth i))
  floor : ∀ k ≤ tree.depth i, ∀ b, 0 ≤ val k b
  pair : ∀ k ≤ tree.depth i, ∀ b d, b ≠ d → gap k ≤ val k b + val k d
  gapLow : ∀ k ≤ tree.depth i, net.size (tree.node i k) ≤ gap k
  step : ∀ k (hk : k < tree.depth i) b,
    let j := tree.node i (k+1)
    val (k+1) b = (net.par j).eps * (net.cost j (tree.path i)[k].2 + val k b)
  stepGap : ∀ k < tree.depth i, gap (k+1) =
    (net.par (tree.node i (k+1))).eps * (net.par (tree.node i (k+1))).delta

namespace Track

variable {net} {i : I} (out : net.Track i B)

def Hit (b : Fin B) := out.val (tree.depth i) b = out.red b

def Safe (k : ℕ) (b : Fin B) : Prop :=
  net.Good (tree.path (tree.node i k)) ∧
  (net.size (tree.node i k) < out.val k b ∨ ¬out.Hit b) ∧
  ∀ d, b ≠ d → out.gap k < out.val k b + out.val k d

end Track
end Network
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Outputs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

open Forest

variable {I : Type} {B V h : ℕ}

abbrev Space (I : Type) (B V : ℕ) := Vec (Port I B V)
abbrev Form (I : Type) (B V : ℕ) := Space I B V →ₗ[ℝ] ℝ

def W (i : I) (l : Fin V) : Form I B V := LinearMap.proj (i,none,false,l)
def P (i : I) (l : Fin V) : Form I B V := W i l + LinearMap.proj (i,none,true,l)
def terminal (i : I) (b : Fin B) (pos : Position V) : Form I B V := LinearMap.proj (i,some b,pos)

def base (i : I) (pos : Position V) : Form I B V :=
  if pos.1 then P i pos.2 else W i pos.2

variable (tree : Forest I (Fin V) h)

def quick (i : I) (pos : Position V) (b : Fin B) : Form I B V :=
  (if tree.depth i < h then base i pos else 0) + terminal i b pos

def output (eps : I → ℝ) (i : I) (pos : Position V) (b : Fin B) : ℕ → Form I B V
  | 0 => quick tree i pos b
  | k+1 => if hk : k < tree.depth i then
      P (tree.node i (k+1)) (tree.path i)[k].2 + eps (tree.node i (k+1)) • output eps i pos b k
    else output eps i pos b k

theorem output_next (eps : I → ℝ) (i : I) (pos : Position V) (b : Fin B) {k : ℕ}
    (hk : k < tree.depth i) (x : Space I B V) :
    output tree eps i pos b (k+1) x =
      P (tree.node i (k+1)) (tree.path i)[k].2 x + eps (tree.node i (k+1)) * output tree eps i pos b k x := by
  simp [output,hk]

def impulse (i : I) (b : Fin B) (w v f g : Values V) : Space I B V := by
  classical
  exact fun (j,role,kind,l) => if j = i then
    match role with
    | none => if kind then v l - w l else w l
    | some d => if d = b then (if kind then g l else f l) else 0
    else 0

namespace impulse

variable (i : I) (b : Fin B) (w v f g : Values V)

@[simp] theorem width (l : Fin V) : W i l (impulse i b w v f g) = w l := by simp [W,impulse]

@[simp] theorem price (l : Fin V) : P i l (impulse i b w v f g) = v l := by simp [P,W,impulse]

@[simp] theorem endpt (d : Fin B) (pos : Position V) :
    terminal i d pos (impulse i b w v f g) =
      if d = b then (if pos.1 then g pos.2 else f pos.2) else 0 := by
  cases pos; simp [terminal,impulse]

end impulse

def Silent (x : Space I B V) (i : I) : Prop := ∀ role pos, x (i,role,pos) = 0

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Scene
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

open Forest

variable {I : Type} {L V h B : ℕ} {code : Bundles L V}
  {tree : Forest I (Fin V) h} {net : Network tree code} {b : Fin B}

structure Scene (net : Network tree code) (b : Fin B) where
  data : ∀ i, tree.depth i < h → SampleData (net.par i)
  z : I → Values V
  p : I → Values V
  out : ∀ i, Position V → net.Track i B
  feasible : ∀ i hi, (data i hi).Prices (z i) (p i)
  cost : ∀ i hi, (data i hi).cost (p i) = net.cost i
  raised : ∀ i pos d, 0 ≤ (out i pos).red d ∧ (out i pos).red d ≤ (out i pos).val (tree.depth i) d
  first : ∀ i, tree.depth i < h → ∀ l d, d ≠ b → z i l ≤ (out i (false,l)).val 0 d
  second : ∀ i, tree.depth i < h → ∀ l d, d ≠ b →
    (net.par i).eps * (net.cost i l + (net.par i).lam) ≤ (out i (true,l)).val 0 d
  firstGap : ∀ i, tree.depth i < h → ∀ l, (out i (false,l)).gap 0 = (net.par i).mu
  secondGap : ∀ i, tree.depth i < h → ∀ l, (out i (true,l)).gap 0 = (net.par i).allow
  leaf : ∀ i, ¬ tree.depth i < h → ∀ pos d, d ≠ b → (out i pos).gap 0 < (out i pos).val 0 d

namespace Scene

variable (scene : Scene net b)

def hits : Set I := {i | ∃ pos, (scene.out i pos).Hit b}

def Quiet (dir : Space I B V) (i : I) : Prop :=
  Silent dir i ∨
  (∃ hi : tree.depth i < h, ∃ w v f g, (scene.data i hi).Motion (scene.z i) (scene.p i) w v f g ∧
    dir = impulse i b w v f g ∧ ∀ pos, 0 < (scene.out i pos).val 0 b) ∨
  (¬ tree.depth i < h ∧ ∃ f, dir = impulse i b 0 0 f 0)

def speed (net : Network tree code) (dir : Space I B V) (i : I) (pos : Position V) (k : ℕ) (d : Fin B) :=
  output tree (fun j => (net.par j).eps) i pos d k dir

def Stationary (dir : Space I B V) : Prop :=
  (∀ i, scene.Quiet dir i) ∧ ∀ i pos k, k ≤ tree.depth i → ∀ d,
    speed net dir i pos k d ≠ 0 → (scene.out i pos).Safe k d

def Extreme (usable : Set (Port I B V)) : Prop :=
  ∀ dir ∈ supported usable, scene.Stationary dir → dir = 0

end Scene
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Panels
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

open Forest

structure Line where
  slope : ℝ
  offset : ℝ

instance instCoeFunLineForallReal : CoeFun Line (fun _ => ℝ → ℝ) := ⟨fun f x => f.slope * x + f.offset⟩

namespace Line

def const (a : ℝ) : Line := ⟨0,a⟩
instance instAdd : Add Line := ⟨fun f g => ⟨f.slope+g.slope,f.offset+g.offset⟩⟩
instance instSMulReal : SMul ℝ Line := ⟨fun a f => ⟨a*f.slope,a*f.offset⟩⟩

@[simp] theorem const_apply (a x : ℝ) : const a x = a := by change 0*x+a=a; ring
@[simp] theorem add_apply (f g : Line) (x : ℝ) : (f+g) x = f x + g x := by
  change (f.slope+g.slope)*x+(f.offset+g.offset) = (f.slope*x+f.offset)+(g.slope*x+g.offset)
  ring
@[simp] theorem smul_apply (a : ℝ) (f : Line) (x : ℝ) : (a • f) x = a * f x := by
  change (a*f.slope)*x+a*f.offset = a*(f.slope*x+f.offset)
  ring

end Line

variable {I : Type} {L V h B N : ℕ} {code : Bundles L V}

abbrev Probe (N B : ℕ) := Fin N × Fin B

structure Panel (I : Type) (B V : ℕ) (i : I) where
  Row : Type
  [finite : Fintype Row]
  coeff : Row → Form I B V
  rhs : Row → Line
  mono : ∀ r, Monotone (coeff r)
  pos : ∀ r, 0 < coeff r 1
  individual : ∀ role pos, ∃ r, coeff r = LinearMap.proj (i,role,pos)
  localizes : ∀ r, ∃ b : Fin B, ∀ x, (∀ pos, x (i,none,pos) = 0 ∧ x (i,some b,pos) = 0) →
    coeff r x = 0

attribute [instance] Panel.finite

namespace Panel

variable {i : I} (panel : Panel I B V i)

def Feasible (time : ℝ) (x : Space I B V) : Prop := ∀ r, panel.rhs r time ≤ panel.coeff r x
def Stops (time : ℝ) (x dir : Space I B V) : Prop :=
  ∀ r, panel.coeff r x = panel.rhs r time → panel.coeff r dir = 0

def Leaf (time shift : ℝ) (b : Fin B) : Prop :=
  ∀ x, panel.Feasible time x →
    (∀ pos d, d ≠ b → 1 < terminal i d pos x - shift) ∧
    ((∀ pos, shift ≤ terminal i b pos x) → ∀ f, panel.Stops time x (impulse i b 0 0 f 0))

def Internal {par : Parameters code} (time shift : ℝ) (b : Fin B) (data : SampleData par) : Prop :=
  ∀ x, panel.Feasible time x →
    let z := fun l => W i l x - shift/2 - data.shift
    let p := fun l => P i l x - shift
    let value := fun pos d => base i pos x + terminal i d pos x - shift
    data.Prices z p ∧
    (∀ l d, d ≠ b → z l ≤ value (false,l) d) ∧
    (∀ l d, d ≠ b → par.eps * (data.cost p l + par.lam) ≤ value (true,l) d) ∧
    ((∀ pos, 0 < value pos b) → ∀ w v f g, data.Motion z p w v f g →
      panel.Stops time x (impulse i b w v f g))

end Panel

structure Plan (tree : Forest I (Fin V) h) (code : Bundles L V) (ep : Episodes N) (B C : ℕ) where
  time : Probe N B → ℝ
  interior : ∀ t, time t ∈ Ioo (ep.left t.1) (ep.right t.1)
  panel : ∀ i, Panel I B V i
  rows : ∀ i, Fintype.card (panel i).Row ≤ C*N*B^2
  par : I → Parameters code
  shift : I → Probe N B → ℝ
  tangent : I → Probe N B → Line
  touches : ∀ i t, tangent i t (time t) = shift i t
  below : ∀ i s t, tangent i s (time t) ≤ shift i t
  root : ∀ i, tree.depth i = 0 → ∀ t, shift i t = 0
  margin : ∀ i j l, tree.path i = (j,l) :: tree.path j →
    10*(par j).delta < if tree.depth i < h then (par i).allow else 1/2
  data : ∀ i, tree.depth i < h → Probe N B → SampleData (par i)
  child : ∀ i j l (he : tree.path i = (j,l) :: tree.path j) t,
    (data j (Network.parent_bound he) t).child = shift i t
  leaf : ∀ i, ¬tree.depth i < h → ∀ t, (panel i).Leaf (time t) (shift i t) t.2
  internal : ∀ i hi t, (panel i).Internal (time t) (shift i t) t.2 (data i hi t)

namespace Plan

variable {tree : Forest I (Fin V) h} {ep : Episodes N} {C : ℕ} (plan : Plan tree code ep B C)

def size (i : I) := if tree.depth i < h then (plan.par i).allow else (1/2 : ℝ)
theorem size_pos (i : I) : 0 < plan.size i := by
  unfold size
  split
  · exact (plan.par i).allow_pos
  · norm_num

def price (t : Probe N B) (x : Space I B V) (i : I) (l : Fin V) := P i l x - plan.shift i t

def net (t : Probe N B) (x : Space I B V) : Network tree code where
  par := plan.par
  cost i := if hi : tree.depth i < h then (plan.data i hi t).cost (plan.price t x i) else 0
  size := plan.size
  positive := plan.size_pos
  internal i hi := by simp [size,hi]
  margin := plan.margin

def eps (i : I) := (plan.par i).eps

def gap (i : I) (pos : Position V) (k : ℕ) :=
  if k = 0 then if tree.depth i < h then
    if pos.1 then (plan.par i).allow else (plan.par i).mu
    else 1
  else plan.eps (tree.node i k) * (plan.par (tree.node i k)).delta

theorem gap_low (i : I) (pos : Position V) {k : ℕ} (hk : k ≤ tree.depth i) :
    plan.size (tree.node i k) ≤ plan.gap i pos k := by
  cases k with
  | zero =>
    change plan.size i ≤ plan.gap i pos 0
    by_cases hi : tree.depth i < h
    · simp only [gap,size,hi,↓reduceIte]
      split
      · rfl
      · exact (plan.par i).floorSmall
    · norm_num [gap,size,hi]
  | succ k =>
    have hi := Network.parent_bound (tree.step_node i hk)
    simp only [size,gap,hi,Nat.succ_ne_zero,↓reduceIte,eps,Parameters.allow,mul_div_assoc]
    let par := plan.par (tree.node i (k+1))
    exact mul_le_mul_of_nonneg_left (by linarith [par.lsmall,par.dpos] : par.lam/4 ≤ par.delta) par.epos.le

end Plan
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_ModuleRows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

open Forest

variable {I : Type} {L V h B N C : ℕ} {code : Bundles L V}
  {tree : Forest I (Fin V) h} {ep : Episodes N}

theorem output_positive (eps : I → ℝ) (he : ∀ i, 0 < eps i) (i : I) (pos : Position V)
    (b : Fin B) (k : ℕ) : Monotone (output tree eps i pos b k) ∧ 0 < output tree eps i pos b k 1 := by
  induction k with
  | zero =>
    simp only [output,quick,base]
    split
    · split
      · exact ⟨fun _ _ hh => add_le_add (add_le_add (hh _) (hh _)) (hh _),by norm_num [P,W,terminal]⟩
      · exact ⟨fun _ _ hh => add_le_add (hh _) (hh _),by norm_num [W,terminal]⟩
    · rw [zero_add]
      exact ⟨fun _ _ hh => hh _,one_pos⟩
  | succ k ih =>
    rw [output]
    split
    · exact ⟨fun _ _ hh => add_le_add (add_le_add (hh _) (hh _))
        (mul_le_mul_of_nonneg_left (ih.1 hh) (he _).le),
        add_pos (add_pos one_pos one_pos) (mul_pos (he _) ih.2)⟩
    · exact ih

namespace Plan

variable (plan : Plan tree code ep B C)

abbrev Red (I : Type) (B V : ℕ) := I × Position V × Fin B
abbrev Pairs (tree : Forest I (Fin V) h) (N B : ℕ) :=
  Σ i, Position V × Fin (tree.depth i + 1) × Probe N B × Fin B × Fin B

abbrev Rows := (Σ i, (plan.panel i).Row) ⊕ Red I B V ⊕ Pairs tree N B

def red (i : I) (pos : Position V) (b : Fin B) : plan.Rows := .inr (.inl (i,pos,b))

def pair (i : I) (pos : Position V) (k : Fin (tree.depth i + 1)) (t : Probe N B) (b d : Fin B) :
    plan.Rows := .inr (.inr ⟨i,pos,k,t,b,d⟩)

def coeff : plan.Rows → Form I B V
  | .inl ⟨i,r⟩ => (plan.panel i).coeff r
  | .inr (.inl (i,pos,b)) => output tree plan.eps i pos b (tree.depth i)
  | .inr (.inr ⟨i,pos,k,_,b,d⟩) =>
    if b = d then output tree plan.eps i pos b k
    else output tree plan.eps i pos b k + output tree plan.eps i pos d k

def line (i : I) (k : ℕ) (t : Probe N B) :=
  if k = tree.depth i then Line.const 0 else plan.tangent (tree.node i k) t

theorem root_shift (i : I) (t : Probe N B) : plan.shift (tree.node i (tree.depth i)) t = 0 :=
  plan.root _ (by rw [tree.depth_node i le_rfl,Nat.sub_self]) _

theorem line_touch (i : I) (k : ℕ) (t : Probe N B) :
    plan.line i k t (plan.time t) = plan.shift (tree.node i k) t := by
  unfold line
  split
  · subst k; simp [plan.root_shift]
  · exact plan.touches ..

def rhs : plan.Rows → Line
  | .inl ⟨i,r⟩ => (plan.panel i).rhs r
  | .inr (.inl _) => Line.const 0
  | .inr (.inr ⟨i,pos,k,t,b,d⟩) =>
    if b = d then plan.line i k t else (2 : ℝ) • plan.line i k t + Line.const (plan.gap i pos k)

def color : plan.Rows → Option (Fin B × I)
  | .inr (.inl (i,_,b)) => some (b,i)
  | _ => none

theorem coeff_pos (r : plan.Rows) : Monotone (plan.coeff r) ∧ 0 < plan.coeff r 1 := by
  have hout := output_positive (tree := tree) (B := B) plan.eps (fun i => (plan.par i).epos)
  rcases r with ⟨i,r⟩ | ⟨i,pos,b⟩ | ⟨i,pos,k,t,b,d⟩
  · exact ⟨(plan.panel i).mono r,(plan.panel i).pos r⟩
  · exact hout ..
  · simp only [coeff]
    split
    · exact hout ..
    · exact ⟨fun _ _ hh => add_le_add ((hout ..).1 hh) ((hout ..).1 hh),add_pos (hout ..).2 (hout ..).2⟩

theorem ordinary (x : Port I B V) : ∃ r, ∃ w : ℝ, plan.color r = none ∧
    0 < w ∧ plan.coeff r = w • LinearMap.proj x := by
  obtain ⟨i,role,pos⟩ := x
  obtain ⟨r,hr⟩ := (plan.panel i).individual role pos
  exact ⟨.inl ⟨i,r⟩,1,rfl,one_pos,by simpa [coeff] using hr⟩

def block : Blocking (Port I B V) plan.Rows where
  coeff := plan.coeff
  slope r := (plan.rhs r).slope
  offset r := (plan.rhs r).offset
  monotone r := (plan.coeff_pos r).1
  positive r := (plan.coeff_pos r).2
  individual x := by obtain ⟨r,w,_,hw⟩ := plan.ordinary x; exact ⟨r,w,hw⟩

def raised (t : Probe N B) (a : Red I B V → ℝ) : plan.Rows → ℝ
  | .inr (.inl r) => a r
  | r => plan.rhs r (plan.time t)

def value (t : Probe N B) (x : Space I B V) (i : I) (pos : Position V) (k : ℕ) (b : Fin B) :=
  output tree plan.eps i pos b k x - plan.shift (tree.node i k) t

theorem value_root (t : Probe N B) (x : Space I B V) (i : I) (pos : Position V) (b : Fin B) :
    plan.value t x i pos (tree.depth i) b = plan.coeff (plan.red i pos b) x := by
  simp [value,plan.root_shift,coeff,red]

theorem value_internal (t : Probe N B) (x : Space I B V) (i : I) (hi : tree.depth i < h)
    (pos : Position V) (b : Fin B) :
    plan.value t x i pos 0 b = base i pos x + terminal i b pos x - plan.shift i t := by
  simp [value,output,quick,hi,Forest.node]

theorem value_leaf (t : Probe N B) (x : Space I B V) (i : I) (hi : ¬tree.depth i < h)
    (pos : Position V) (b : Fin B) :
    plan.value t x i pos 0 b = terminal i b pos x - plan.shift i t := by
  simp [value,output,quick,hi,Forest.node]

theorem value_step (t : Probe N B) (x : Space I B V) (i : I) (pos : Position V) (k : ℕ)
    (hk : k < tree.depth i) (b : Fin B) :
    let j := tree.node i (k+1)
    plan.value t x i pos (k+1) b =
      plan.eps j * ((plan.net t x).cost j (tree.path i)[k].2 + plan.value t x i pos k b) := by
  have edge := tree.step_node i hk
  have hi := Network.parent_bound edge
  simp only [value,output_next _ _ _ _ _ hk,net,hi,↓reduceDIte,SampleData.cost,plan.child _ _ _ edge,
    price,eps]
  field_simp [(plan.par (tree.node i (k+1))).epos.ne']
  ring

end Plan
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_ModuleVertex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer.Plan

open Forest

variable {I : Type} {L V h B N C : ℕ} {code : Bundles L V}
  {tree : Forest I (Fin V) h} {ep : Episodes N} {plan : Plan tree code ep B C}
  {t : Probe N B} {x : Space I B V} {a : Red I B V → ℝ}

structure Feasible (plan : Plan tree code ep B C) (t : Probe N B) (a : Red I B V → ℝ)
    (x : Space I B V) : Prop where
  raise : ∀ i pos d, 0 ≤ a (i,pos,d) ∧ a (i,pos,d) ≤ plan.size (tree.node i (tree.depth i))
  rows : ∀ row, plan.raised t a row ≤ plan.coeff row x

namespace Feasible

variable (hf : plan.Feasible t a x)

include hf

theorem panel (i : I) : (plan.panel i).Feasible (plan.time t) x := fun r => hf.rows (.inl ⟨i,r⟩)

theorem floor (i : I) (pos : Position V) (k : ℕ) (hk : k ≤ tree.depth i) (b : Fin B) :
    0 ≤ plan.value t x i pos k b := by
  have hh := hf.rows (plan.pair i pos ⟨k,by omega⟩ t b b)
  simpa [pair,raised,rhs,coeff,value,plan.line_touch] using hh

theorem pairs (i : I) (pos : Position V) (k : ℕ) (hk : k ≤ tree.depth i) (b d : Fin B) (hne : b ≠ d) :
    plan.gap i pos k ≤ plan.value t x i pos k b + plan.value t x i pos k d := by
  have hh := hf.rows (plan.pair i pos ⟨k,by omega⟩ t b d)
  simp only [pair,raised,rhs,coeff,hne,↓reduceIte,Line.add_apply,Line.smul_apply,Line.const_apply,
    plan.line_touch,LinearMap.add_apply] at hh
  unfold value
  linarith

def track (i : I) (pos : Position V) : (plan.net t x).Track i B where
  val := plan.value t x i pos
  gap := plan.gap i pos
  red d := a (i,pos,d)
  raised d := (hf.raise i pos d).2
  floor := hf.floor i pos
  pair := hf.pairs i pos
  gapLow _ hk := plan.gap_low i pos hk
  step := plan.value_step t x i pos
  stepGap k _ := by simp [gap,eps,net]

def scene : Scene (plan.net t x) t.2 where
  data i hi := plan.data i hi t
  z i l := W i l x - plan.shift i t/2 - if hi : tree.depth i < h then (plan.data i hi t).shift else 0
  p := plan.price t x
  out := hf.track
  feasible i hi := by
    simp only [hi,↓reduceDIte]
    exact (plan.internal i hi t x (hf.panel i)).1
  cost i hi := by simp [net,hi]
  raised i pos d := by
    refine ⟨(hf.raise i pos d).1,?_⟩
    change a (i,pos,d) ≤ plan.value t x i pos (tree.depth i) d
    rw [value_root]
    exact hf.rows (plan.red i pos d)
  first i hi l d hd := by
    simp only [hi,↓reduceDIte,track,plan.value_internal t x i hi]
    exact (plan.internal i hi t x (hf.panel i)).2.1 l d hd
  second i hi l d hd := by
    simp only [net,hi,↓reduceDIte,track,plan.value_internal t x i hi]
    exact (plan.internal i hi t x (hf.panel i)).2.2.1 l d hd
  firstGap i hi l := by simp [track,gap,hi,net]
  secondGap i hi l := by simp [track,gap,hi,net]
  leaf i hi pos d hd := by
    simp only [track,gap,hi,↓reduceIte,plan.value_leaf t x i hi]
    exact (plan.leaf i hi t x (hf.panel i)).1 pos d hd

end Feasible

end OAI.Geometry.Hirsch.Layer.Plan
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_ModuleSupport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

open Forest

variable {I : Type} {L V h B N C : ℕ} {code : Bundles L V}
  {tree : Forest I (Fin V) h} {ep : Episodes N}

def origin (i : I) (pos : Position V) (b : Fin B) :=
  insert (i,some b,pos) (keys B (i,pos.2))

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_ModulePlan
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

open Forest

namespace Plan

variable {client : Program} {A : Type} [Nonempty A] {L V h H B N C : ℕ} [NeZero V]
  {code : Bundles L V} {src : Forest client.Coord (Upgrade V A) (h+2*H)}
  {ep : Episodes N} (plan : Plan src.physical code ep B C)

def paint : Coloring (src.device plan.block) client B where
  color := plan.color
  covered b i := ⟨plan.red i (false,0) b,rfl⟩
  ordinary := plan.ordinary

end Plan

def PlanTheorem : Prop :=
  ∀ rate : ℕ, ∃ L V C : ℕ, 2 ≤ L ∧ 0 < V ∧ (2*V)^rate ≤ L ∧ ∃ code : Bundles L V,
    ∀ h, 0 < h → ∀ (I : Type) (tree : Forest I (Fin V) h) B, 0 < B →
      ∀ ep : Episodes (L^h), Nonempty (Plan tree code ep B C)

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Stencil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

open Forest

variable {I : Type} {L V B N : ℕ} {code : Bundles L V} {par : Parameters code}

def Supported {T : Type} (time value : T → ℝ) : Prop :=
  ∀ t, ∃ f : Line, f (time t) = value t ∧ ∀ s, f (time s) ≤ value s

abbrev Index (B V : ℕ) := Option (Fin B) × Position V
abbrev Stencil (code : Bundles L V) (B : ℕ) := Index B V ⊕ Fin V ⊕ code.Contest

def widths (i : I) : Space I B V →ₗ[ℝ] Values V := LinearMap.pi (W i)
def prices (i : I) : Space I B V →ₗ[ℝ] Values V := LinearMap.pi (P i)

def standard (par : Parameters code) (i : I) : Stencil code B → Form I B V
  | .inl key => LinearMap.proj (i,key)
  | .inr (.inl l) => P i l
  | .inr (.inr e) => (code.bid par.q e).comp (prices i)

def bound (data : SampleData par) (D : ℝ) (b : Fin B) : Stencil code B → ℝ
  | .inl (none,false,_) => D/2
  | .inl (none,true,_) => D/2 - data.shift - 3*par.mu
  | .inl (some d,false,_) => D/2 - data.shift - if d = b then par.sigma else 0
  | .inl (some d,true,_) => par.eps * (data.child + if d = b then -par.lam else par.lam)
  | .inr (.inl _) => D - par.K*par.eps
  | .inr (.inr e) => (D + par.eps * data.offset e.1) * code.bid par.q e 1

def coarseForm (i : I) (c : Values V) : Form I B V := (dot c).comp (widths i)

def adjusted (data : SampleData par) (D : ℝ) (w : Values V) :=
  fun l => w l - D/2 - data.shift

theorem dot_adjusted (data : SampleData par) (D : ℝ) (w c : Values V) :
    dot c (adjusted data D w) = dot c w - (D/2 + data.shift) * dot c 1 := by
  have he : adjusted data D w = w - (D/2 + data.shift) • 1 := by
    ext l; simp [adjusted] <;> ring
  rw [he,map_sub,map_smul,smul_eq_mul]

theorem bid_formula (data : SampleData par) (D : ℝ) (p : Values V) (e : code.Contest) :
    par.eps * code.bid par.q e (data.u (fun l => p l - D) e.1) =
      (D + par.eps * data.offset e.1) * code.bid par.q e 1 - code.bid par.q e p := by
  have he : par.eps • data.u (fun l => p l - D) e.1 = (D + par.eps * data.offset e.1) • 1 - p := by
    ext l
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.one_apply,mul_one,SampleData.u]
    field_simp [par.epos.ne'] <;> ring
  simpa only [map_smul,smul_eq_mul,map_sub] using congrArg (code.bid par.q e) he

theorem dot_mono {c : Values V} (hc : 0 ≤ c) : Monotone (dot c) :=
  fun _ _ hh => Finset.sum_le_sum (s := Finset.univ) fun l _ => mul_le_mul_of_nonneg_left (hh l) (hc l)

theorem dot_weights {c c' w : Values V} (hc : c ≤ c') (hw : 0 ≤ w) : dot c w ≤ dot c' w :=
  Finset.sum_le_sum (s := Finset.univ) fun l _ => mul_le_mul_of_nonneg_right (hc l) (hw l)

def Localized (i : I) (form : Form I B V) :=
  ∃ b : Fin B, ∀ x, (∀ pos, x (i,none,pos) = 0 ∧ x (i,some b,pos) = 0) → form x = 0

theorem standard_ok [NeZero B] (par : Parameters code) (i : I) (r : Stencil code B) :
    Monotone (standard par i r) ∧ 0 < standard par i r 1 ∧ Localized i (standard par i r) := by
  rcases r with ⟨role,pos⟩ | l | e
  · refine ⟨fun _ _ h => h _,one_pos,?_⟩
    cases role with
    | none => exact ⟨0,fun _ h => (h _).1⟩
    | some b => exact ⟨b,fun _ h => (h _).2⟩
  · exact ⟨fun _ _ h => add_le_add (h _) (h _),add_pos one_pos one_pos,
      0,fun _ h => (congrArg₂ (· + ·) (h (false,l)).1 (h (true,l)).1).trans (add_zero _)⟩
  · refine ⟨fun _ _ h => code.bid_mono par.qpos.le e (fun l => add_le_add (h _) (h _)),?_,0,?_⟩
    · apply (code.bid_pos par.qpos e).trans_le
      exact code.bid_mono par.qpos.le e (fun _ => le_add_of_nonneg_right zero_le_one)
    · intro x hx
      apply code.bid_zero
      intro l _
      change x (i,none,false,l) + x (i,none,true,l) = 0
      rw [(hx _).1,(hx _).1,add_zero]

theorem coarse_ok [NeZero B] (i : I) (c : Values V) (hc : 0 ≤ c) (hp : 0 < dot c 1) :
    Monotone (coarseForm (B := B) i c) ∧ 0 < coarseForm (B := B) i c 1 ∧
      Localized (B := B) i (coarseForm i c) := by
  refine ⟨fun _ _ h => dot_mono hc (fun l => h _),hp,0,fun x hx => ?_⟩
  have he : widths i x = 0 := funext fun l => (hx (false,l)).1
  change dot c (widths i x) = 0
  rw [he,map_zero]

structure Plate (time : Probe N B → ℝ) (par : Parameters code)
    (data : Probe N B → SampleData par) (D : Probe N B → ℝ) (C : ℕ) : Prop where
  count : ∀ t, (data t).cuts.card ≤ C
  weights : ∀ t c, c ∈ (data t).cuts → 0 ≤ c ∧ 0 < dot c 1
  ordinary : ∀ r : Stencil code B, Supported time (fun t => bound (data t) (D t) t.2 r)
  extra : ∀ t c, c ∈ (data t).cuts → ∀ mask,
    let v := replace par.M c mask
    ∃ line : Line, line (time t) = 1 + (D t/2 + (data t).shift) * dot v 1 ∧
      ∀ s ≠ t, ∀ w : Values V, (∀ l, D s/2 ≤ w l) →
        Expanded (data s).cuts par.M (adjusted (data s) (D s) w) → line (time s) < dot v w

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_LocalRows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.Geometry.Hirsch.Layer

open Forest

variable {I : Type} {L V B : ℕ} {code : Bundles L V} {par : Parameters code}
  {data : SampleData par} {D : ℝ} {b : Fin B} {i : I} {x : Space I B V}

def Standard (data : SampleData par) (D : ℝ) (b : Fin B) (i : I) (x : Space I B V) :=
  ∀ r, bound data D b r ≤ standard par i r x

theorem Standard.lower (hs : Standard data D b i x) (l : Fin V) : D/2 ≤ W i l x :=
  hs (.inl (none,false,l))

theorem Standard.prices (hs : Standard data D b i x)
    (hc : Expanded data.cuts par.M (adjusted data D (widths i x))) :
    data.Prices (adjusted data D (widths i x)) (fun l => P i l x - D) := by
  refine ⟨fun l => ?_,hc,fun l => ?_,fun l => ?_,fun e => ?_⟩
  · change -data.shift ≤ W i l x - D/2 - data.shift
    linarith [hs.lower l]
  · have hh : D - par.K*par.eps ≤ P i l x := hs (.inr (.inl l))
    linarith
  · have hh : D/2 - data.shift - 3*par.mu ≤ x (i,none,true,l) := hs (.inl (none,true,l))
    change W i l x - D/2 - data.shift - 3*par.mu ≤ W i l x + x (i,none,true,l) - D
    linarith
  · apply nonpos_of_mul_nonpos_right _ par.epos
    rw [bid_formula]
    exact sub_nonpos.mpr (hs (.inr (.inr e)))

theorem Standard.first (hs : Standard data D b i x) (l : Fin V) (d : Fin B) (hd : d ≠ b) :
    W i l x - D/2 - data.shift ≤ W i l x + terminal i d (false,l) x - D := by
  have hh := hs (.inl (some d,false,l))
  simp only [bound,standard,hd,↓reduceIte,sub_zero] at hh
  unfold terminal
  linarith

theorem cost_mul (data : SampleData par) (p : Values V) (l : Fin V) :
    par.eps * data.cost p l = p l + par.eps * data.child := by
  unfold SampleData.cost
  field_simp [par.epos.ne']

theorem Standard.second (hs : Standard data D b i x) (l : Fin V) (d : Fin B) (hd : d ≠ b) :
    par.eps * (data.cost (fun l => P i l x - D) l + par.lam) ≤
      P i l x + terminal i d (true,l) x - D := by
  have hh := hs (.inl (some d,true,l))
  simp only [bound,standard,hd,↓reduceIte] at hh
  rw [mul_add,cost_mul]
  unfold terminal
  linarith

theorem standard_stops {w v f g : Values V}
    (hp : ∀ pos, 0 < base i pos x + terminal i b pos x - D)
    (hm : data.Motion (fun l => W i l x - D/2 - data.shift) (fun l => P i l x - D) w v f g)
    (r : Stencil code B) (he : standard par i r x = bound data D b r) :
    standard par i r (impulse i b w v f g) = 0 := by
  rcases r with ⟨_ | d,kind,l⟩ | l | e
  · cases kind
    · change W i l x = D/2 at he
      change W i l _ = _
      rw [impulse.width]
      exact (hm.first l (by linarith [data.shiftPos,par.mupos])).1
    · change x (i,none,true,l) = D/2-data.shift-3*par.mu at he
      have ht := hm.priceLink l (show W i l x + x (i,none,true,l) - D = _ by linarith)
      simp [standard,impulse,ht]
  · change terminal i d (kind,l) _ = _
    rw [impulse.endpt]
    by_cases hd : d = b
    swap
    · simp [hd]
    subst d
    cases kind
    · simp only [bound,standard,↓reduceIte] at he
      have hh : 0 < W i l x + terminal i b (false,l) x - D := hp (false,l)
      unfold terminal at hh
      simp [hm.firstLink l (by linarith)]
    · simp only [bound,standard,↓reduceIte] at he
      have hh : 0 < P i l x + terminal i b (true,l) x - D := hp (true,l)
      unfold terminal at hh
      have ht : par.lam < data.cost (fun l => P i l x - D) l := by
        apply lt_of_mul_lt_mul_left _ par.epos.le
        rw [cost_mul]
        linarith
      simp [hm.secondLink l ht]
  · change P i l x = D-par.K*par.eps at he
    change P i l _ = 0
    rw [impulse.price]
    exact hm.floor l (by linarith)
  · have ht : code.bid par.q e (data.u (fun l => P i l x - D) e.1) = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left par.epos.ne'
      rw [bid_formula]
      exact sub_eq_zero.mpr he.symm
    change code.bid par.q e (prices i (impulse i b w v f g)) = 0
    have hv : prices i (impulse i b w v f g) = v := funext fun l => impulse.price i b w v f g l
    rw [hv]
    exact hm.contest _ ht

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Plate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.Geometry.Hirsch.Layer

open Forest

namespace Supported

variable {T : Type} {time value : T → ℝ} (hs : Supported time value)

def line (t : T) := (hs t).choose

theorem touch (t : T) : hs.line t (time t) = value t := (hs t).choose_spec.1

theorem below (s t : T) : hs.line s (time t) ≤ value t := (hs s).choose_spec.2 t

end Supported

theorem replace_le {V : ℕ} {M : ℝ} {c : Values V} (hc : ∀ l, c l ≤ M) (mask : Fin V → Bool) :
    c ≤ replace M c mask := by intro l; unfold replace; split <;> simp [hc]

namespace Plate

variable {I : Type} {L V B N C : ℕ} {code : Bundles L V} {par : Parameters code}
  {time D : Probe N B → ℝ} {data : Probe N B → SampleData par} (plate : Plate time par data D C)

abbrev Rows (data : Probe N B → SampleData par) :=
  Σ t, Stencil code B ⊕ (↥(data t).cuts × (Fin V → Bool))

def normal (i : I) : Rows data → Form I B V
  | ⟨_,.inl r⟩ => standard par i r
  | ⟨_,.inr (c,m)⟩ => coarseForm i (replace par.M c.val m)

def rhs : Rows data → Line
  | ⟨t,.inl r⟩ => (plate.ordinary r).line t
  | ⟨t,.inr (c,m)⟩ => (plate.extra t c.val c.property m).choose

variable [NeZero B]

include plate in
theorem valid (i : I) (r : Rows data) :
    Monotone (normal i r) ∧ 0 < normal i r 1 ∧ Localized i (normal i r) := by
  rcases r with ⟨t,r | ⟨c,m⟩⟩
  · exact standard_ok par i r
  · obtain ⟨hn,hp⟩ := plate.weights t c.val c.property
    have hh := replace_le ((data t).bounded _ c.property) m
    exact coarse_ok i _ (hn.trans hh) (hp.trans_le (dot_weights hh zero_le_one))

variable [NeZero N]

def panel (i : I) : Panel I B V i where
  Row := Rows data
  coeff := normal i
  rhs := plate.rhs
  mono r := (plate.valid i r).1
  pos r := (plate.valid i r).2.1
  individual role pos := ⟨⟨(0,0),.inl (.inl (role,pos))⟩,rfl⟩
  localizes r := (plate.valid i r).2.2

theorem internal (i : I) (t : Probe N B) : (plate.panel i).Internal (time t) (D t) t.2 (data t) := by
  intro x hx
  have hs : Standard (data t) (D t) t.2 i x := by
    intro r
    exact ((plate.ordinary r).touch t).symm.trans_le (hx ⟨t,.inl r⟩)
  have hc : Expanded (data t).cuts par.M (adjusted (data t) (D t) (widths i x)) := by
    intro c hh m
    rw [dot_adjusted,le_sub_iff_add_le]
    exact (plate.extra t c hh m).choose_spec.1.symm.trans_le (hx ⟨t,.inr (⟨c,hh⟩,m)⟩)
  refine ⟨hs.prices hc,hs.first,hs.second,fun hp w v f g hm r he => ?_⟩
  rcases r with ⟨s,r | ⟨c,m⟩⟩
  · exact standard_stops hp hm r (le_antisymm (he.trans_le ((plate.ordinary r).below s t)) (hs r))
  · by_cases ht : t = s
    swap
    · exact ((plate.extra s _ c.property m).choose_spec.2 t ht _ hs.lower hc).ne' he |>.elim
    subst s
    have hh : dot (replace par.M c.val m) (adjusted (data t) (D t) (widths i x)) = 1 := by
      rw [dot_adjusted,sub_eq_iff_eq_add]
      exact he.trans (plate.extra t _ c.property m).choose_spec.1
    change dot _ (widths i (impulse i t.2 w v f g)) = 0
    have hw : widths i (impulse i t.2 w v f g) = w := funext fun l => impulse.width i t.2 w v f g l
    rw [hw]
    exact hm.coarse _ c.property m hh

def budget (code : Bundles L V) (C : ℕ) :=
  5*V + Fintype.card code.Contest + C*2^V

theorem rows (i : I) : Fintype.card (plate.panel i).Row ≤ budget code C * N * B^2 := by
  change Fintype.card (Rows data) ≤ _
  rw [Fintype.card_sigma]
  have hb := NeZero.pos B
  calc
    _ ≤ ∑ _ : Probe N B, B * budget code C := by
      apply Finset.sum_le_sum
      intro t _
      rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_fun]
      have h₁ : Fintype.card (Stencil code B) = (B+1)*(2*V) + (V + Fintype.card code.Contest) := by
        simp [Stencil,Index,Position]
      rw [h₁,Fintype.card_fin,Fintype.card_bool]
      unfold budget
      have h₂ := Nat.mul_le_mul_right (2^V) (plate.count t)
      have h₃ := Nat.le_mul_of_pos_left (Fintype.card code.Contest + C*2^V) hb
      nlinarith
    _ = _ := by simp [Probe] <;> ring

end Plate
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Envelopes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Filter
open scoped Topology

namespace OAI.Geometry.Hirsch.Layer

variable {T : Type} {time : T → ℝ}

def tangent (x : ℝ) : Line := ⟨2*x,-x^2⟩

@[simp] theorem tangent_self (x : ℝ) : tangent x x = x^2 := by change 2*x*x+-x^2 = _; ring

theorem tangent_le (x y : ℝ) : tangent x y ≤ y^2 := by
  change 2*x*y+-x^2 ≤ _
  nlinarith [sq_nonneg (y-x)]

theorem tangent_lt {x y : ℝ} (hn : x ≠ y) : tangent x y < y^2 := by
  change 2*x*y+-x^2 < _
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]

namespace Supported

theorem const (time : T → ℝ) (a : ℝ) : Supported time (fun _ => a) :=
  fun _ => ⟨Line.const a,Line.const_apply ..,fun _ => (Line.const_apply ..).le⟩

theorem add {f g : T → ℝ} (hf : Supported time f) (hg : Supported time g) :
    Supported time (fun t => f t + g t) := by
  intro t
  refine ⟨hf.line t + hg.line t,by simp [touch],fun s => ?_⟩
  simpa using add_le_add (hf.below t s) (hg.below t s)

theorem scale {f : T → ℝ} (hf : Supported time f) {a : ℝ} (ha : 0 ≤ a) :
    Supported time (fun t => a * f t) := by
  intro t
  refine ⟨a • hf.line t,by simp [touch],fun s => ?_⟩
  simpa using mul_le_mul_of_nonneg_left (hf.below t s) ha

theorem square (time : T → ℝ) : Supported time (fun t => (time t)^2) :=
  fun t => ⟨tangent (time t),tangent_self _,fun s => tangent_le _ (time s)⟩

end Supported

theorem small_positive {p : ℝ → Prop} (hp : ∀ᶠ x in 𝓝 (0 : ℝ), p x) : ∃ x > 0, p x := by
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp hp
  exact ⟨r/2,half_pos hr,hh (by rw [Real.dist_eq,sub_zero,abs_of_pos (half_pos hr)]; linarith)⟩

theorem eventually_small {a b : ℝ} (hb : 0 < b) : ∀ᶠ x in 𝓝 (0 : ℝ), x*a < b := by
  exact (continuous_id.mul continuous_const).continuousAt.eventually_lt continuous_const.continuousAt
    (by simpa using hb)

theorem eventually_big {a b : ℝ} (ha : 0 < a) : ∀ᶠ x : ℝ in atTop, b < x*a :=
  (eventually_gt_atTop (b/a)).mono fun _ hh => (div_lt_iff₀ ha).mp hh

theorem perturb_square [Finite T] (hi : Function.Injective time) {R : ℝ} (hr : 0 < R) (f : T → ℝ) :
    ∀ᶠ a in 𝓝 (0 : ℝ), Supported time (fun t => R*(time t)^2 + a*f t) := by
  have ev : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ t s, a*(f t - f s) ≤ R*((time s)^2 - tangent (time t) (time s)) := by
    apply eventually_all.mpr; intro t
    apply eventually_all.mpr; intro s
    by_cases hn : t = s
    · subst s; simp
    · exact (eventually_small (mul_pos hr (sub_pos.mpr (tangent_lt (hi.ne hn))))).mono fun _ h => h.le
  filter_upwards [ev] with a ha t
  refine ⟨R • tangent (time t) + Line.const (a*f t),by simp,fun s => ?_⟩
  simp only [Line.add_apply,Line.smul_apply,Line.const_apply]
  linarith [ha t s]

theorem big_square [Finite T] (hi : Function.Injective time) (f : T → ℝ) :
    ∀ᶠ a : ℝ in atTop, Supported time (fun t => a*((time t)^2-1) + f t) := by
  have ev : ∀ᶠ a : ℝ in atTop, ∀ t s, f t - f s ≤ a*((time s)^2 - tangent (time t) (time s)) := by
    apply eventually_all.mpr; intro t
    apply eventually_all.mpr; intro s
    by_cases hn : t = s
    · subst s; simp
    · exact (eventually_big (sub_pos.mpr (tangent_lt (hi.ne hn)))).mono fun _ h => h.le
  filter_upwards [ev] with a ha t
  refine ⟨a • tangent (time t) + Line.const (f t-a),by simp <;> ring,fun s => ?_⟩
  simp only [Line.add_apply,Line.smul_apply,Line.const_apply]
  linarith [ha t s]

structure Carrier (time : T → ℝ) (block : T → ℕ) where
  line : ℕ → Line
  zero : line 0 = Line.const 0
  highest : ∀ t j, j ≠ block t → line j (time t) < line (block t) (time t)

namespace Carrier

variable {block : T → ℕ}

def staircase (sep : ℕ → ℝ) : ℕ → Line
  | 0 => Line.const 0
  | n+1 => staircase sep n + ⟨1,-sep n⟩

theorem exists_of_order [Finite T] (ho : ∀ s t, block s < block t → time s < time t) :
    Nonempty (Carrier time block) := by
  classical
  have hs : ∀ j : ℕ, ∃ x : ℝ, (∀ t, block t ≤ j → time t < x) ∧ (∀ t, j < block t → x < time t) := by
    intro j
    let left := {t | block t ≤ j}
    let right := {t | j < block t}
    by_cases hl : left.Nonempty
    swap
    · obtain ⟨m,hm⟩ := Finite.bddBelow_range time
      exact ⟨m-1,fun t ht => (hl ⟨t,ht⟩).elim,fun t _ => by linarith [hm (mem_range_self t)]⟩
    by_cases hr : right.Nonempty
    swap
    · obtain ⟨m,hm⟩ := Finite.bddAbove_range time
      exact ⟨m+1,fun t _ => by linarith [hm (mem_range_self t)],fun t ht => (hr ⟨t,ht⟩).elim⟩
    obtain ⟨s,hs,hmax⟩ := left.toFinite.exists_maximalFor time left hl
    obtain ⟨t,ht,hmin⟩ := right.toFinite.exists_minimalFor time right hr
    obtain ⟨x,hx,hy⟩ := exists_between (ho s t (lt_of_le_of_lt hs ht))
    refine ⟨x,fun u hu => lt_of_le_of_lt ?_ hx,fun u hu => lt_of_lt_of_le hy ?_⟩
    · exact le_of_not_gt (fun hh => hh.not_ge (hmax hu hh.le))
    · exact le_of_not_gt (fun hh => hh.not_ge (hmin hu hh.le))
  choose sep hl hr using hs
  refine ⟨⟨staircase sep,rfl,fun t j hn => ?_⟩⟩
  let f := fun n => staircase sep n (time t)
  have step : ∀ n, f (n+1) = f n + time t - sep n := by
    intro n
    unfold f; rw [staircase,Line.add_apply]
    change _ + (1 * time t + -sep n) = _
    ring
  rcases lt_or_gt_of_ne hn with hh | hh
  · have inc : ∀ n, j < n → n ≤ block t → f j < f n := by
      intro n
      induction n with
      | zero => omega
      | succ n ih =>
        intro h₁ h₂
        have hu : f n < f (n+1) := by rw [step]; linarith [hr n t (by omega)]
        rcases Nat.eq_or_lt_of_le (by omega : j ≤ n) with rfl | hj
        · exact hu
        · exact (ih hj (by omega)).trans hu
    exact inc _ hh le_rfl
  · have dec : ∀ n, block t < n → f n < f (block t) := by
      intro n
      induction n with
      | zero => omega
      | succ n ih =>
        intro h₁
        have hu : f (n+1) < f n := by rw [step]; linarith [hl n t (by omega)]
        rcases Nat.eq_or_lt_of_le (by omega : block t ≤ n) with he | hj
        · exact he.symm ▸ hu
        · exact hu.trans (ih hj)
    exact dec _ hh

end Carrier
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Carriers
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Filter
open scoped Topology

namespace OAI.Geometry.Hirsch.Layer

variable {T : Type} {time : T → ℝ} {block : T → ℕ}

namespace Carrier

variable (c : Carrier time block)

def val (t : T) := c.line (block t) (time t)

theorem support : Supported time c.val := by
  refine fun t => ⟨c.line (block t),rfl,fun s => ?_⟩
  by_cases he : block t = block s
  · rw [he]; rfl
  · exact (c.highest s _ he).le

def lift (scale bend : ℝ) (t : T) := scale * c.val t + bend*(time t)^2

theorem supported {a R : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ R) : Supported time (c.lift a R) :=
  (c.support.scale ha).add ((Supported.square time).scale hr)

def extend (a R w : ℝ) (t : T) (f : Line) :=
  f + w • (a • c.line (block t) + R • tangent (time t))

theorem extend_touch (a R w : ℝ) (t : T) (f : Line) :
    c.extend a R w t f (time t) = f (time t) + w*c.lift a R t := by
  simp [extend,lift,val]

theorem extend_le {a R w : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ R) (hw : 0 ≤ w) (t s : T) (f : Line) :
    c.extend a R w t f (time s) ≤ f (time s) + w*c.lift a R s := by
  simp only [extend,Line.add_apply,Line.smul_apply,lift,val]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ?_ ha) (mul_le_mul_of_nonneg_left ?_ hr)) hw) _
  · by_cases he : block t = block s
    · rw [he]
    · exact (c.highest s _ he).le
  · exact tangent_le ..

theorem extend_lt {R w : ℝ} (hr : 0 ≤ R) (hw : 0 < w) {t s : T} (hn : block t ≠ block s)
    (f : Line) (v : ℝ) :
    ∀ᶠ a : ℝ in atTop, c.extend a R w t f (time s) < v + w*c.lift a R s := by
  have hh := mul_pos hw (sub_pos.mpr (c.highest s _ hn))
  filter_upwards [eventually_big (b := f (time s)-v) hh] with a ha
  simp only [extend,Line.add_apply,Line.smul_apply,lift,val]
  linarith [mul_le_mul_of_nonneg_left (tangent_le (time t) (time s)) (mul_nonneg hw.le hr)]

theorem patch [Finite T] {R w : ℝ} (hr : 0 ≤ R) (hw : 0 < w) (value : T → ℝ)
    (hs : ∀ t, ∃ f : Line, f (time t) = value t ∧ ∀ s, block s = block t → f (time s) ≤ value s) :
    ∀ᶠ a : ℝ in atTop, Supported time (fun t => value t + w*c.lift a R t) := by
  apply eventually_all.mpr
  intro t
  obtain ⟨f,hf,hl⟩ := hs t
  have ev : ∀ᶠ a : ℝ in atTop, ∀ s, c.extend a R w t f (time s) ≤ value s + w*c.lift a R s := by
    apply eventually_all.mpr
    intro s
    by_cases he : block s = block t
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
      exact (c.extend_le ha hr hw.le t s f).trans (add_le_add_left (hl s he) _)
    · exact (c.extend_lt hr hw (Ne.symm he) f (value s)).mono (fun _ h => h.le)
  filter_upwards [ev] with a ha
  exact ⟨c.extend a R w t f,(c.extend_touch a R w t f).trans (by rw [hf]),ha⟩

end Carrier

structure Shift (time : T → ℝ) (block : T → ℕ) (size : ℝ) where
  carrier : Carrier time block
  scale : ℝ
  bend : ℝ
  scalePos : 0 < scale
  bendPos : 0 ≤ bend
  small : bend ≤ size/200

namespace Shift

variable {size : ℝ} (s : Shift time block size)

def val := s.carrier.lift s.scale s.bend

def line (n : ℕ) := s.scale • s.carrier.line n

theorem value (t : T) : s.val t = s.line (block t) (time t) + s.bend*(time t)^2 := by
  simp [val,Carrier.lift,Carrier.val,line]

theorem perturb [Finite T] (hi : Function.Injective time) (hb : 0 < s.bend) (f : T → ℝ) :
    ∀ᶠ a in 𝓝 (0 : ℝ), Supported time (fun t => s.val t + a*f t) := by
  filter_upwards [perturb_square hi hb f] with a ha
  simpa only [val,Carrier.lift,add_assoc] using (s.carrier.support.scale s.scalePos.le).add ha

end Shift
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Atlas
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Filter
open scoped Topology

namespace OAI.Geometry.Hirsch.Layer

variable {T : Type} {L V C : ℕ} {code : Bundles L V}
  {time : T → ℝ} {block : T → ℕ} {site : T → Fin L}

structure Atlas (code : Bundles L V) (time : T → ℝ) (block : T → ℕ) (site : T → Fin L) (C : ℕ) where
  cuts : T → Finset (Values V)
  count : ∀ t, (cuts t).card ≤ C
  weights : ∀ t c, c ∈ cuts t → 0 ≤ c ∧ 0 < dot c 1
  identifies : ∀ t y, y ∈ (region (cuts t)).body.extremePoints ℝ → code.Identifies (site t) y
  minorant : ∀ t c, c ∈ cuts t → ∃ f : Line, f (time t) = 1 ∧
    ∀ s, block s = block t → s ≠ t → ∃ d, f (time s) < d ∧ ∀ w ∈ (region (cuts s)).body, d ≤ dot c w

namespace Atlas

variable (atlas : Atlas code time block site C)

def Ready (M sigma : ℝ) (g : T → ℝ) : Prop :=
  ∀ t c, c ∈ atlas.cuts t → ∀ mask,
    let v := replace M c mask
    ∃ f : Line, f (time t) = 1 + (sigma * g t) * dot v 1 ∧
      ∀ s, block s = block t → s ≠ t → ∀ w ∈ (region (atlas.cuts s)).body, f (time s) < dot c w

theorem ready [Finite T] (M : ℝ) (g : T → ℝ) : ∀ᶠ sigma in 𝓝 (0 : ℝ), atlas.Ready M sigma g := by
  have ev : ∀ᶠ sigma in 𝓝 (0 : ℝ), ∀ t (c : ↥(atlas.cuts t)) (mask : Fin V → Bool),
      ∃ f : Line, f (time t) = 1 + (sigma*g t)*dot (replace M c.val mask) 1 ∧
        ∀ s, block s = block t → s ≠ t → ∀ w ∈ (region (atlas.cuts s)).body, f (time s) < dot c.val w := by
    apply eventually_all.mpr; intro t
    apply eventually_all.mpr; intro c
    apply eventually_all.mpr; intro mask
    obtain ⟨f,hf,hl⟩ := atlas.minorant t _ c.property
    let a := dot (replace M c.val mask) 1
    have hh : ∀ᶠ sigma in 𝓝 (0 : ℝ), ∀ s, block s = block t → s ≠ t →
        ∀ w ∈ (region (atlas.cuts s)).body, f (time s) + sigma*g t*a < dot c.val w := by
      apply eventually_all.mpr; intro s
      by_cases he : block s = block t ∧ s ≠ t
      · obtain ⟨d,hd,hw⟩ := hl s he.1 he.2
        filter_upwards [eventually_small (a := g t*a) (sub_pos.mpr hd)] with sigma hs _ _ w hv
        linarith [hw w hv]
      · exact Eventually.of_forall (fun _ h₁ h₂ => (he ⟨h₁,h₂⟩).elim)
    filter_upwards [hh] with sigma hs
    refine ⟨f + Line.const (sigma*g t*a),?_,?_⟩
    · simp only [Line.add_apply,Line.const_apply,hf,a]
    · simpa only [Line.add_apply,Line.const_apply] using hs
  exact ev.mono (fun _ hh t c hc => hh t ⟨c,hc⟩)

theorem bounded [Finite T] : ∃ M > 0, ∀ t c, c ∈ atlas.cuts t → ∀ l, c l ≤ M := by
  let f := fun a : Σ t, ↥(atlas.cuts t) × Fin V => a.2.1.val a.2.2
  obtain ⟨K,hK⟩ := Finite.bddAbove_range f
  exact ⟨max 1 K,one_pos.trans_le (le_max_left ..),fun t c hc l =>
    (hK (mem_range_self ⟨t,⟨c,hc⟩,l⟩)).trans (le_max_right ..)⟩

end Atlas

theorem coarse_lower {par : Parameters code} (data : SampleData par) {D : ℝ} {w c v : Values V}
    (hc : 0 ≤ c) (hcv : c ≤ v) (hw : ∀ l, D/2 ≤ w l) :
    dot c (scaled par.M (adjusted data D w)) + dot v 1 / 2 * D ≤ dot v w := by
  let z := adjusted data D w
  let y := scaled par.M z
  let u := w - (D/2) • 1
  have hy : 0 ≤ y := scaled_nonneg par.Mpos.le z
  have hu : y ≤ u := by
    intro l
    have hh : y l ≤ max (z l) 0 := by
      rw [← scaled_eq par.Mpos.le]
      exact le_mul_of_one_le_right (hy l) (dilation_one par.Mpos.le z)
    refine hh.trans (max_le ?_ ?_)
    · simp only [u,z,adjusted,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
      linarith [data.shiftPos]
    · simpa [u] using hw l
  have hle := (dot_weights hcv hy).trans (dot_mono (hc.trans hcv) hu)
  unfold u at hle
  rw [map_sub,map_smul,smul_eq_mul] at hle
  change dot c y + _ ≤ _
  linarith

theorem coarse_patch [Finite T] (carrier : Carrier time block) (R : ℝ) (hr : 0 ≤ R)
    {par : Parameters code} (data : T → SampleData par) (t : T) (c : Values V)
    (hc : 0 ≤ c) (hp : 0 < dot c 1) (hm : ∀ l, c l ≤ par.M) (mask : Fin V → Bool)
    (f : Line) (hf : f (time t) = 1 + (data t).shift * dot (replace par.M c mask) 1)
    (hgap : ∀ s, block s = block t → s ≠ t → ∀ w ∈ (region (data s).cuts).body, f (time s) < dot c w) :
    ∀ᶠ a : ℝ in atTop,
      let D := carrier.lift a R
      let v := replace par.M c mask
      ∃ line : Line, line (time t) = 1 + (D t/2 + (data t).shift) * dot v 1 ∧
        ∀ s ≠ t, ∀ w : Values V, (∀ l, D s/2 ≤ w l) →
          Expanded (data s).cuts par.M (adjusted (data s) (D s) w) → line (time s) < dot v w := by
  let v := replace par.M c mask
  let k := dot v 1 / 2
  have hcv : c ≤ v := replace_le hm mask
  have hk : 0 < k := half_pos (hp.trans_le (dot_weights hcv zero_le_one))
  have ev : ∀ᶠ a : ℝ in atTop, ∀ s, block s ≠ block t →
      carrier.extend a R k t f (time s) < 0 + k * carrier.lift a R s := by
    apply eventually_all.mpr; intro s
    by_cases he : block s = block t
    · simp [he]
    · exact (carrier.extend_lt hr hk (Ne.symm he) f 0).mono fun _ hh _ => hh
  filter_upwards [ev,eventually_ge_atTop (0 : ℝ)] with a ha hn
  refine ⟨carrier.extend a R k t f,?_,fun s hs w hw he => ?_⟩
  · calc
      _ = f (time t) + k * carrier.lift a R t := carrier.extend_touch ..
      _ = _ := by rw [hf]; unfold k v; ring
  · have hy := (expanded_iff par.Mpos.le (data s).bounded).mp he
    apply lt_of_lt_of_le _ (coarse_lower (data s) hc hcv hw)
    by_cases hb : block s = block t
    · exact (carrier.extend_le hn hr hk.le t s f).trans_lt (add_lt_add_left (hgap s hb hs _ hy) _)
    · have hz := dot_mono hc (show 0 ≤ scaled par.M _ from (mem_region.mp hy).1)
      rw [map_zero] at hz
      exact (ha s hb).trans_le (add_le_add_left hz _)

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Parameters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Filter
open scoped Topology

namespace OAI.Geometry.Hirsch.Layer

variable {T : Type} {L V C : ℕ} {code : Bundles L V}
  {time : T → ℝ} {block : T → ℕ} {site : T → Fin L}

structure Setup (atlas : Atlas code time block site C) where
  child : T → ℝ
  offset : T → Fin L → ℝ
  delta : ℝ
  lam : ℝ
  g : T → ℝ
  pos : 0 < lam
  small : lam ≤ delta/4
  nonneg : ∀ t, 0 ≤ g t
  current : ∀ t, -delta ≤ offset t (site t) + child t ∧ offset t (site t) + child t ≤ -delta/2

namespace Setup

variable {atlas : Atlas code time block site C} (cfg : Setup atlas)

structure Result where
  par : Parameters code
  data : T → SampleData par
  cuts : ∀ t, (data t).cuts = atlas.cuts t
  child : ∀ t, (data t).child = cfg.child t
  offset : ∀ t, (data t).offset = cfg.offset t
  shift : ∀ t, (data t).shift = par.sigma * cfg.g t
  delta : par.delta = cfg.delta
  lam : par.lam = cfg.lam
  ready : atlas.Ready par.M par.sigma cfg.g

variable [Finite T]

theorem range : ∃ K upper : ℝ, 0 < K ∧ 0 < upper ∧
    ∀ t s, 0 < cfg.offset t s + K ∧ cfg.offset t s + K ≤ upper := by
  obtain ⟨A,hA⟩ := Finite.bddAbove_range (fun p : T × Fin L => |cfg.offset p.1 p.2|)
  let K := |A|+1
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,2*K,hK,by positivity,fun t s => ?_⟩
  have hh : |cfg.offset t s| < K := (hA (mem_range_self (t,s))).trans_lt (by unfold K; linarith [le_abs_self A])
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hh
  constructor <;> linarith

theorem sigma (M : ℝ) : ∃ sigma > 0, atlas.Ready M sigma cfg.g ∧
    ∀ t, M*(V*(sigma*cfg.g t)) ≤ 1 := by
  apply small_positive
  apply Eventually.and (atlas.ready M cfg.g)
  apply eventually_all.mpr
  intro t
  filter_upwards [eventually_small (a := M*V*cfg.g t) one_pos] with sigma hh
  linarith

theorem epsilon {tau mu : ℝ} (hm : 0 < mu) (ht : 3*mu < tau) (K lower : ℝ) :
    ∃ eps > 0, eps*cfg.lam/4 ≤ mu ∧ K*eps < 2*mu ∧
      (∀ t, eps*(cfg.lam/4-cfg.child t)+3*mu ≤ tau) ∧
      ∀ t s, eps*(cfg.offset t s+lower)+3*mu ≤ tau := by
  apply small_positive
  have ev : ∀ a : ℝ, ∀ᶠ eps in 𝓝 (0 : ℝ), eps*a+3*mu ≤ tau :=
    fun a => (eventually_small (a := a) (sub_pos.mpr ht)).mono (fun _ hh => by linarith)
  have ev₁ := eventually_all.mpr (fun t => ev (cfg.lam/4-cfg.child t))
  have ev₂ := eventually_all.mpr (fun t => eventually_all.mpr (fun s => ev (cfg.offset t s+lower)))
  filter_upwards [ev₁,ev₂,eventually_small (a := cfg.lam) hm,eventually_small (a := K) hm]
    with eps h₁ h₂ h₃ h₄
  exact ⟨by linarith,by linarith,h₁,h₂⟩

theorem result : Nonempty cfg.Result := by
  obtain ⟨M,hM,hcuts⟩ := atlas.bounded
  obtain ⟨sig,hsg,hready,hsize⟩ := cfg.sigma M
  obtain ⟨K,U,hK,hU,hrange⟩ := cfg.range
  have hd : 0 < cfg.delta := by linarith [cfg.pos,cfg.small]
  obtain ⟨q,hq,hhalf,hqsmall⟩ : ∃ q > 0, q ≤ 1/2 ∧ q*(2*U) ≤ cfg.delta/2 := by
    apply small_positive
    filter_upwards [eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2),
      eventually_small (a := 2*U) (half_pos hd)] with q h₁ h₂
    exact ⟨h₁.le,h₂.le⟩
  obtain ⟨low,_,htight⟩ := code.tight_bound hq hhalf hU.le
  choose bound hbound hnear using fun t => pinned_vertex (atlas.cuts t) (half_pos hsg)
  obtain ⟨tau,ht,hle⟩ : ∃ tau > 0, ∀ t, tau ≤ bound t :=
    small_positive (eventually_all.mpr fun t => eventually_le_nhds (hbound t))
  let mu := tau/4
  have hm : 0 < mu := by unfold mu; linarith
  obtain ⟨eps,he,hf,hprice,hlo,hhi⟩ := cfg.epsilon hm (by unfold mu; linarith : 3*mu < tau) K low
  let par : Parameters code := {
    M := M, sigma := sig, mu := mu, eps := eps, lam := cfg.lam, delta := cfg.delta, K := K,
    upper := U, lower := low, q := q, tau := tau,
    Mpos := hM, sigpos := hsg, mupos := hm, epos := he, lpos := cfg.pos, lsmall := cfg.small,
    Kpos := hK, upos := hU, qpos := hq, qhalf := hhalf, qsmall := hqsmall,
    floorSmall := hf, priceSmall := hprice, small := by unfold mu; linarith, tight := htight }
  let data : T → SampleData par := fun t => {
    cuts := atlas.cuts t, site := site t, child := cfg.child t, offset := cfg.offset t, shift := sig*cfg.g t,
    shiftPos := mul_nonneg hsg.le (cfg.nonneg t), shiftSmall := hsize t, current := cfg.current t,
    range := hrange t, lowPrice := hlo t, tightPrice := hhi t, bounded := hcuts t,
    identifies := atlas.identifies t, near := hnear t tau (hle t) }
  exact ⟨⟨par,data,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,rfl,rfl,hready⟩⟩

end Setup
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Compatibility
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Filter
open scoped Topology

namespace OAI.Geometry.Hirsch.Layer

theorem Supported.congr {T : Type} {time f g : T → ℝ} (hs : Supported time f)
    (he : ∀ t, f t = g t) : Supported time g := funext he ▸ hs

variable {N B L V C : ℕ} {code : Bundles L V}
  {time : Probe N B → ℝ} {block : Probe N B → ℕ} {site : Probe N B → Fin L}
  {atlas : Atlas code time block site C}

structure Setup.Compatible (cfg : Setup atlas) : Prop where
  price : Supported time (fun t => -cfg.g t)
  first : ∀ d, Supported time (fun t => -cfg.g t - if d = t.2 then 1 else 0)
  second : ∀ d, Supported time (fun t => cfg.child t + if d = t.2 then -cfg.lam else cfg.lam)
  offset : ∀ s t, ∃ f : Line, ∀ u, block u = block t → cfg.offset u s = f (time u)

namespace Setup.Result

variable {cfg : Setup atlas} (res : cfg.Result) (c : Carrier time block) {R : ℝ}

theorem ordinary (hg : cfg.Compatible) (hr : 0 ≤ R) (r : Stencil code B) :
    ∀ᶠ a : ℝ in atTop, Supported time (fun t => bound (res.data t) (c.lift a R t) t.2 r) := by
  have hd : ∀ᶠ a : ℝ in atTop, Supported time (c.lift a R) :=
    (eventually_ge_atTop 0).mono fun _ ha => c.supported ha hr
  let par := res.par
  rcases r with ⟨_ | d,_ | _,l⟩ | l | e
  · filter_upwards [hd] with a ha
    exact (ha.scale (a := 1/2) (by norm_num)).congr (fun _ => by simp [bound] <;> ring)
  · filter_upwards [hd] with a ha
    have h₁ := (ha.scale (a := 1/2) (by norm_num)).add (hg.price.scale par.sigpos.le)
    apply (h₁.add (Supported.const time (-3*par.mu))).congr
    intro t
    simp only [bound,res.shift,par]
    ring
  · filter_upwards [hd] with a ha
    have h₁ := (ha.scale (a := 1/2) (by norm_num)).add ((hg.first d).scale par.sigpos.le)
    apply h₁.congr
    intro t
    simp only [bound,res.shift,par]
    split <;> ring
  · apply Eventually.of_forall
    intro a
    apply ((hg.second d).scale par.epos.le).congr
    intro t
    simp only [bound,res.child,res.lam,par]
  · filter_upwards [hd] with a ha
    exact ha.add (Supported.const time (-(par.K*par.eps)))
  · have ev : ∀ᶠ a : ℝ in atTop,
        Supported time (fun t => par.eps * cfg.offset t e.1 + 1*c.lift a R t) := by
      apply c.patch hr one_pos
      intro t
      obtain ⟨f,hf⟩ := hg.offset e.1 t
      exact ⟨par.eps • f,by simp [hf t rfl],fun s hs => by simp [hf s hs]⟩
    filter_upwards [ev] with a ha
    apply (ha.scale (code.bid_pos par.qpos e).le).congr
    intro t
    simp only [bound,res.offset,par]
    ring

theorem plate (hg : cfg.Compatible) (hr : 0 ≤ R) :
    ∀ᶠ a : ℝ in atTop, Plate time res.par res.data (c.lift a R) C := by
  have ho := eventually_all.mpr (res.ordinary c hg hr)
  have hc : ∀ᶠ a : ℝ in atTop, ∀ t (v : ↥(res.data t).cuts) (mask : Fin V → Bool),
      let D := c.lift a R
      let w := replace res.par.M v.val mask
      ∃ line : Line, line (time t) = 1 + (D t/2 + (res.data t).shift) * dot w 1 ∧
        ∀ s ≠ t, ∀ y : Values V, (∀ l, D s/2 ≤ y l) →
          Expanded (res.data s).cuts res.par.M (adjusted (res.data s) (D s) y) → line (time s) < dot w y := by
    apply eventually_all.mpr; intro t
    apply eventually_all.mpr; intro v
    apply eventually_all.mpr; intro m
    have hv : v.val ∈ atlas.cuts t := (res.cuts t) ▸ v.property
    obtain ⟨f,hf,hl⟩ := res.ready t v.val hv m
    obtain ⟨hn,hp⟩ := atlas.weights t _ hv
    apply coarse_patch c R hr res.data t v.val hn hp ((res.data t).bounded _ v.property) m f
    · rw [res.shift]; exact hf
    · intro s hs hn w hw
      rw [res.cuts s] at hw
      exact hl s hs hn w hw
  filter_upwards [ho,hc] with a h₁ h₂
  refine ⟨fun t => ?_,fun t => ?_,h₁,fun t v hv => h₂ t ⟨v,hv⟩⟩
  · rw [res.cuts]; exact atlas.count t
  · rw [res.cuts]; exact atlas.weights t

end Setup.Result

theorem compatible (atlas : Atlas code time block site C)
    (hi : Function.Injective time) (ht : ∀ t, time t ∈ Icc 0 1)
    {prev : Probe N B → ℕ} (link : ∀ t, block t * L + (site t).val = prev t)
    {size : ℝ} (hp : 0 < size) (shift : Shift time prev size) (hb : 0 < shift.bend) :
    ∃ cfg : Setup atlas, cfg.Compatible ∧ cfg.child = shift.val ∧ 10*cfg.delta < size := by
  let delta := size/20
  have hd : 0 < delta := by unfold delta; linarith
  let sign := fun (d : Fin B) (t : Probe N B) => if d = t.2 then (-1 : ℝ) else 1
  have ev := eventually_all.mpr (fun d => shift.perturb hi hb (sign d))
  obtain ⟨lam,hl,hlow,hsec⟩ := small_positive ((eventually_le_nhds (by linarith : 0 < delta/4)).and ev)
  let ind := fun (d : Fin B) (t : Probe N B) => if d = t.2 then (-1 : ℝ) else 0
  obtain ⟨A,hA,hfirst⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (eventually_all.mpr (fun d => big_square hi (ind d)))).exists
  let g := fun t => A*(1-(time t)^2)
  have small : ∀ t, (time t)^2 ≤ 1 := fun t => by nlinarith [(ht t).1,(ht t).2]
  let offset := fun t (s : Fin L) => -(shift.line (block t*L+s.val) (time t)) - delta
  let cfg : Setup atlas := {
    child := shift.val, offset := offset, delta := delta, lam := lam, g := g, pos := hl, small := hlow,
    nonneg := fun t => mul_nonneg hA.le (sub_nonneg.mpr (small t)),
    current := fun t => by
      unfold offset
      rw [link,shift.value]
      have h₁ := mul_le_mul_of_nonneg_left (small t) hb.le
      have h₂ := mul_nonneg hb.le (sq_nonneg (time t))
      unfold delta
      constructor <;> linarith [shift.small] }
  refine ⟨cfg,⟨?_,?_,?_,?_⟩,rfl,by change 10*(size/20) < size; linarith⟩
  · apply (((Supported.square time).scale hA.le).add (Supported.const time (-A))).congr
    intro t; dsimp only [cfg,g] <;> ring
  · intro d; apply (hfirst d).congr
    intro t; dsimp only [cfg,g,ind]; split <;> ring
  · intro d; apply (hsec d).congr
    intro t; dsimp only [cfg,sign]; split <;> ring
  · intro s t
    refine ⟨(-1 : ℝ) • shift.line (block t*L+s.val) + Line.const (-delta),fun u hu => ?_⟩
    simp [cfg,offset,hu,sub_eq_add_neg]

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Leaves
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Filter

namespace OAI.Geometry.Hirsch.Layer

open Forest

variable {I : Type} {B V N : ℕ} {ep : Episodes N}

structure Times (ep : Episodes N) (B : ℕ) where
  time : Probe N B → ℝ
  interior : ∀ t, time t ∈ Ioo (ep.left t.1) (ep.right t.1)
  injective : Function.Injective time

namespace Times

variable (times : Times ep B)

theorem unit (t : Probe N B) : times.time t ∈ Icc 0 1 :=
  ⟨((ep.positive _).trans (times.interior t).1).le,((times.interior t).2.trans (ep.interior _)).le⟩

theorem ordered {t s : Probe N B} (he : t.1 < s.1) : times.time t < times.time s :=
  ((times.interior t).2.trans (ep.ordered he)).trans (times.interior s).1

def group (L k : ℕ) (t : Probe N B) := t.1.val / L^k

def site (L k : ℕ) [NeZero L] (t : Probe N B) : Fin L := ⟨group L k t % L,Nat.mod_lt _ (NeZero.pos L)⟩

theorem link (L k : ℕ) [NeZero L] (t : Probe N B) :
    group L (k+1) t * L + (site L k t).val = group L k t := by
  simp only [site,group,pow_succ,← Nat.div_div_eq_div_mul]
  exact Nat.div_add_mod' _ _

theorem group_ordered (L k : ℕ) {t s : Probe N B} (hl : group L k t < group L k s) :
    times.time t < times.time s :=
  times.ordered (lt_of_not_ge (fun hh => hl.not_ge (Nat.div_le_div_right hh)))

def carrier (L k : ℕ) : Carrier times.time (group L k) :=
  Classical.choice (Carrier.exists_of_order (fun _ _ => times.group_ordered L k))

def penalty (A : ℝ) (b : Fin B) (t : Probe N B) :=
  A * (times.time t - times.time (t.1,b))^2 - 1

theorem penalty_high : ∃ A > 0, ∀ b t, b ≠ t.2 → 1 < times.penalty A b t := by
  have ev : ∀ᶠ A : ℝ in atTop, ∀ b t, b ≠ t.2 → 1 < times.penalty A b t := by
    apply eventually_all.mpr; intro b
    apply eventually_all.mpr; intro t
    by_cases hn : b = t.2
    · simp [hn]
    have ht : times.time t ≠ times.time (t.1,b) := times.injective.ne (fun he => hn (congrArg Prod.snd he.symm))
    filter_upwards [eventually_big (b := 2) (sq_pos_of_ne_zero (sub_ne_zero.mpr ht))] with A ha _
    unfold penalty
    linarith
  exact ((eventually_gt_atTop 0).and ev).exists

theorem penalty_patch (L : ℕ) {R A : ℝ} (hr : 0 ≤ R) (ha : 0 ≤ A) (b : Fin B) :
    ∀ᶠ a : ℝ in atTop,
      Supported times.time (fun t => times.penalty A b t + (times.carrier L 0).lift a R t) := by
  have hs : ∀ t, ∃ f : Line, f (times.time t) = times.penalty A b t ∧
      ∀ s, group L 0 s = group L 0 t → f (times.time s) ≤ times.penalty A b s := by
    intro t
    let z := times.time (t.1,b)
    let f : Line := A • (tangent (times.time t) + ⟨-2*z,z^2⟩) + Line.const (-1)
    have he : ∀ y, f y = A*(tangent (times.time t) y - 2*z*y + z^2)-1 := by
      intro y
      simp only [f,Line.add_apply,Line.smul_apply,Line.const_apply]
      ring
    refine ⟨f,?_,fun s hh => ?_⟩
    · rw [he,tangent_self]; unfold penalty z; ring
    · have hn : s.1 = t.1 := Fin.ext (by simpa [group] using hh)
      rw [he,penalty,hn]
      change _ ≤ A*(times.time s - z)^2 - 1
      linarith [mul_le_mul_of_nonneg_left (tangent_le (times.time t) (times.time s)) ha]
  simpa only [one_mul] using (times.carrier L 0).patch hr one_pos _ hs

end Times

variable [NeZero N] [NeZero B]

def leafPanel {time : Probe N B → ℝ} {value : Fin B → Probe N B → ℝ}
    (hs : ∀ b, Supported time (value b)) (i : I) : Panel I B V i where
  Row := Probe N B × Index B V
  coeff r := LinearMap.proj (i,r.2)
  rhs r := r.2.1.elim (Line.const 0) (fun b => (hs b).line r.1)
  mono _ _ _ hh := hh _
  pos _ := one_pos
  individual role pos := ⟨((0,0),role,pos),rfl⟩
  localizes := by
    rintro ⟨_,_ | b,pos⟩
    · exact ⟨0,fun _ hh => (hh pos).1⟩
    · exact ⟨b,fun _ hh => (hh pos).2⟩

theorem leaf_panel {time : Probe N B → ℝ} {value : Fin B → Probe N B → ℝ}
    (hs : ∀ b, Supported time (value b)) (i : I) (t : Probe N B) (D : ℝ)
    (hl : value t.2 t < D) (hu : ∀ d ≠ t.2, 1+D < value d t) :
    (leafPanel (V := V) hs i).Leaf (time t) D t.2 := by
  intro x hx
  refine ⟨fun pos d hd => ?_,fun hp f r he => ?_⟩
  · apply lt_sub_iff_add_lt.mpr
    exact (hu d hd).trans_le (((hs d).touch t).symm.trans_le (hx (t,some d,pos)))
  · obtain ⟨s,_ | d,kind,l⟩ := r
    · cases kind <;> simp [leafPanel,impulse]
    · by_cases hd : d = t.2
      · subst d
        exact ((hp (kind,l)).not_gt (he.trans_le ((hs _).below s t) |>.trans_lt hl)).elim
      · simp [leafPanel,impulse,hd]

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Levels
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Filter

namespace OAI.Geometry.Hirsch.Layer

variable {I : Type} {N B L V C h : ℕ} {code : Bundles L V} {ep : Episodes N}
  (times : Times ep B)

structure Level (I : Type) (code : Bundles L V) (C h k : ℕ) where
  par : Parameters code
  size : ℝ
  positive : 0 < size
  sizeEq : size = if k = 0 then 1/2 else par.allow
  shift : Shift times.time (Times.group L k) size
  bend : k < h → 0 < shift.bend
  top : k = h → shift.bend = 0
  panel : ∀ i : I, Panel I B V i
  count : ∀ i, Fintype.card (panel i).Row ≤ Plate.budget code C * N * B^2
  leaf : k = 0 → ∀ i t, (panel i).Leaf (times.time t) (shift.val t) t.2
  child : Probe N B → ℝ
  data : 0 < k → Probe N B → SampleData par
  childEq : ∀ hk t, (data hk t).child = child t
  internal : ∀ hk i t, (panel i).Internal (times.time t) (shift.val t) t.2 (data hk t)

namespace Level

variable [NeZero N] [NeZero B] [NeZero L] {k : ℕ}

omit [NeZero N] [NeZero B] [NeZero L] in
theorem default_par (code : Bundles L V) : Nonempty (Parameters code) := by
  let atlas : Atlas code (fun _ : Empty => 0) (fun _ => 0) Empty.elim 0 :=
    ⟨Empty.elim,fun t => t.elim,fun t => t.elim,fun t => t.elim,fun t => t.elim⟩
  let cfg : Setup atlas :=
    ⟨Empty.elim,Empty.elim,4,1,Empty.elim,one_pos,by norm_num,fun t => t.elim,fun t => t.elim⟩
  exact ⟨(Classical.choice cfg.result).par⟩

omit [NeZero L] in
theorem bottom (hh : 0 < h) : Nonempty (Level times I code C h 0) := by
  obtain ⟨A,hA,high⟩ := times.penalty_high
  obtain ⟨a,ha,hs⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (eventually_all.mpr (times.penalty_patch L (R := 1/400) (by norm_num) hA.le))).exists
  let sh : Shift times.time (Times.group L 0) (1/2) :=
    ⟨times.carrier L 0,a,1/400,ha,by norm_num,by norm_num⟩
  refine ⟨{
    par := Classical.choice (default_par code), size := 1/2, positive := by norm_num, sizeEq := by simp,
    shift := sh, bend := fun _ => by norm_num [sh], top := fun he => by omega,
    panel := fun i => leafPanel hs i, count := ?_, leaf := ?_, child := 0,
    data := fun hk => (by omega), childEq := fun hk => (by omega), internal := fun hk => (by omega) }⟩
  · intro i
    change Fintype.card (Probe N B × Index B V) ≤ _
    simp only [Probe,Index,Forest.Position,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_option]
    calc
      _ ≤ N*B*((2*B)*(2*V)) := by gcongr; have := NeZero.pos B; omega
      _ = 4*V*N*B^2 := by ring
      _ ≤ _ := by gcongr; unfold Plate.budget; omega
  · intro _ i t
    apply leaf_panel
    · change times.penalty A t.2 t + sh.val t < _
      simp [Times.penalty]
    · intro d hd
      exact add_lt_add_left (high d t hd) _

variable {times}

def Follows (prev : Level times I code C h k) (next : Level times I code C h (k+1)) :=
  next.child = prev.shift.val ∧ 10*next.par.delta < prev.size

theorem advance (prev : Level times I code C h k) (hk : k < h)
    (atlas : Atlas code times.time (Times.group L (k+1)) (Times.site L k) C) :
    ∃ next, prev.Follows next := by
  obtain ⟨cfg,hg,hc,hm⟩ := compatible atlas times.injective times.unit (Times.link L k)
    prev.positive prev.shift (prev.bend hk)
  obtain ⟨res⟩ := cfg.result
  let R := if k+1 = h then 0 else res.par.allow/200
  have hp := res.par.allow_pos
  have hr : 0 ≤ R := by unfold R; split <;> positivity
  obtain ⟨a,ha,plate⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (res.plate (times.carrier L (k+1)) hg hr)).exists
  let sh : Shift times.time (Times.group L (k+1)) res.par.allow :=
    ⟨times.carrier L (k+1),a,R,ha,hr,by unfold R; split <;> linarith⟩
  let next : Level times I code C h (k+1) := {
    par := res.par, size := res.par.allow, positive := hp, sizeEq := by simp,
    shift := sh, bend := fun hh => by simp [sh,R,hh.ne,hp], top := fun hh => by simp [sh,R,hh],
    panel := plate.panel, count := plate.rows, leaf := fun he => by omega,
    child := cfg.child, data := fun _ => res.data, childEq := fun _ => res.child,
    internal := fun _ => plate.internal }
  exact ⟨next,hc,by change 10*res.par.delta < _; rwa [res.delta]⟩

variable (hh : 0 < h) (supply : ∀ k < h,
  Nonempty (Atlas code times.time (Times.group L (k+1)) (Times.site L k) C))

def tower : (k : ℕ) → k ≤ h → Level times I code C h k
  | 0, _ => Classical.choice (bottom times hh)
  | k+1, hk => ((tower k (by omega)).advance hk (Classical.choice (supply k hk))).choose

end Level
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Layers
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

variable {I : Type} {L V h B C : ℕ} {code : Bundles L V}

def Interpolates (code : Bundles L V) (C : ℕ) : Prop :=
  ∀ (T : Type) [Fintype T] (time : T → ℝ) (block : T → ℕ) (site : T → Fin L),
    Function.Injective time → (∀ s t, block s = block t → site s < site t → time s < time t) →
    Nonempty (Atlas code time block site C)

def LayerTheorem : Prop :=
  ∀ rate : ℕ, ∃ L V C : ℕ, 2 ≤ L ∧ 0 < V ∧ (2*V)^rate ≤ L ∧
    ∃ code : Bundles L V, Interpolates code C

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_ProjectionRows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

variable {V : ℕ}

abbrev Halfspace (V : ℕ) := Values V × ℝ

def above (rows : Finset (Halfspace V)) : Set (Values V) :=
  {x | ∀ r ∈ rows, r.2 ≤ dot r.1 x}

@[simp] theorem dot_single (l : Fin V) (x : Values V) : dot (Pi.single l 1) x = x l := by
  simp [dot,Pi.single_apply]

@[simp] theorem dot_zero (x : Values V) : dot 0 x = 0 := by simp [dot]

def mix (a b : ℝ) (r s : Halfspace V) : Halfspace V :=
  (a • r.1 + b • s.1, a*r.2 + b*s.2)

def residual (r : Halfspace V) (v : Values V) := dot r.1 v - r.2

def joinRows (rows : Finset (Halfspace V)) (v : Values V) : Finset (Halfspace V) :=
  rows.image (fun r => (r.1,min r.2 (dot r.1 v))) ∪
    ((rows.filter (fun r => residual r v < 0)) ×ˢ (rows.filter (fun r => 0 < residual r v))).image
      (fun p => mix (residual p.2 v) (-residual p.1 v) p.1 p.2)

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_UpperHull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

variable {V : ℕ}

def upperHull (s : Finset (Values V)) : Set (Values V) :=
  {x | ∃ y ∈ convexHull ℝ (s : Set (Values V)), y ≤ x}

def axes (V : ℕ) : Finset (Halfspace V) := Finset.univ.image (fun l => (Pi.single l 1,0))

structure Models (rows : Finset (Halfspace V)) (s : Finset (Values V)) : Prop where
  proj : axes V ⊆ rows
  nonneg : ∀ r ∈ rows, 0 ≤ r.1
  body : above rows = upperHull s

def costRows (V : ℕ) : ℕ → ℕ
  | 0 => V+1
  | k+1 => costRows V k + (costRows V k)^2

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_StateCuts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

variable {V : ℕ}

def normalized (rows : Finset (Halfspace V)) : Finset (Values V) :=
  (rows.filter (fun r => 0 < r.2)).image (fun r => r.2⁻¹ • r.1)

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_StateSequence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

variable {L V K k : ℕ} {code : Bundles L V}

def micro (s : Fin L) (j : Fin k) := s.val*(k+2)+1+j.val

structure StateSequence (code : Bundles L V) (K k : ℕ) (q : ℝ) where
  states : ℕ → Finset (Values V)
  count : ∀ j, (states j).card ≤ K
  inhabited : ∀ j, (states j).Nonempty
  nonneg : ∀ j x, x ∈ states j → 0 ≤ x
  identifies : ∀ (s : Fin L) (i : Fin k) x, x ∈ states (micro s i) → code.Identifies s x
  merge : ∀ j, j+2 < L*(k+2) → ∀ x ∈ states j, ∀ y ∈ states (j+2),
    ∃ z ∈ states (j+1), ∀ l, z l ≤ q * max (x l) (y l)

def NumericalLayers : Prop :=
  ∀ rate : ℕ, ∃ L V K : ℕ, 2 ≤ L ∧ 0 < V ∧ (2*V)^rate ≤ L ∧
    ∃ code : Bundles L V, ∀ k, 0 < k → Nonempty (StateSequence code K k (1/4))

namespace StateSequence

variable {q : ℝ} (seq : StateSequence code K k q)

def minVal (c : Values V) (j : ℕ) := (seq.states j).inf' (seq.inhabited j) (dot c)

end StateSequence
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Interpolation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Filter
open scoped Topology

namespace OAI.Geometry.Hirsch.Layer

variable {T : Type} [Fintype T] {L V K : ℕ} {code : Bundles L V}
  {time : T → ℝ} {block : T → ℕ} {site : T → Fin L}

def rank (time : T → ℝ) (t : T) : Fin (Fintype.card T + 1) :=
  ⟨{s | time s < time t}.ncard,by simpa using ncard_le_card {s | time s < time t}⟩

def layerIndex (time : T → ℝ) (site : T → Fin L) (t : T) := micro (site t) (rank time t)

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Terms
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.Geometry.Hirsch.Layer

structure World (X : Type) (n : ℕ) where
  layer : X → ℕ
  bound : ∀ x, layer x < n
  live : X → Prop
  step : X → Bool → X
  west : ∀ x, live x → layer (step x false) + 1 = layer x
  east : ∀ x, live x → layer (step x true) = layer x + 1
  rank : X → ℕ
  decrease : ∀ x, live x → ∀ d, rank (step x d) < rank x

namespace World

variable {X : Type} {n : ℕ} (w : World X n)

def Full : Prop :=
  (∀ j < n, ∃ x, w.layer x = j) ∧
  ∀ x y, w.layer x + 2 = w.layer y →
    ∃ z, w.live z ∧ w.step z false = x ∧ w.step z true = y

inductive Shape where
  | tip
  | fork (west east : Shape)

def Shape.depth : Shape → ℕ
  | .tip => 0
  | .fork a b => max a.depth b.depth + 1

abbrev Term (n : ℕ) := Fin n × Shape

def freeStep : Term n → Bool → Term n
  | (i,.tip),_ => (i,.tip)
  | (i,.fork a _),false => (⟨i.val-1,by omega⟩,a)
  | (i,.fork _ b),true => (⟨min (i.val+1) (n-1),by have := i.isLt; omega⟩,b)

def free (n : ℕ) : World (Term n) n where
  layer x := x.1.val
  bound x := x.1.isLt
  live x := x.2 ≠ .tip ∧ 0 < x.1.val ∧ x.1.val+1 < n
  step := freeStep
  west := by rintro ⟨i,_ | ⟨a,b⟩⟩ hh <;> simp_all [freeStep]; omega
  east := by rintro ⟨i,_ | ⟨a,b⟩⟩ hh <;> simp_all [freeStep]; omega
  rank x := x.2.depth
  decrease := by rintro ⟨i,_ | ⟨a,b⟩⟩ hh (_ | _) <;> simp_all [freeStep,Shape.depth]

def turn (d e : Bool) : ℕ := if d = e then 0 else 1

inductive Walk (ok stop : X → Prop) : X → Bool → ℕ → Prop
  | done {x d k} (good : ok x) (last : stop x) : Walk ok stop x d k
  | go {x d e k m} (good : ok x) (live : w.live x) (budget : m + turn d e ≤ k)
      (tail : Walk ok stop (w.step x e) e m) : Walk ok stop x d k

abbrev Escape (ok : X → Prop) := w.Walk ok (fun x => ¬w.live x)

variable {w} {ok stop ok' stop' : X → Prop} {x : X} {d : Bool} {k : ℕ}

theorem induct (w : World X n) (p : X → Prop)
    (step : ∀ x, (w.live x → ∀ d, p (w.step x d)) → p x) : ∀ x, p x := by
  intro x
  induction x using (measure w.rank).wf.induction with
  | h x ih => exact step x (fun hl d => ih _ (w.decrease x hl d))

def distance (n j : ℕ) (d : Bool) := if d then n-1-j else j

def cost (n j : ℕ) (d : Bool) (k : ℕ) := k*n + distance n j d

end World
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_PathSlack
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer.World

variable {X : Type} {n V : ℕ} (w : World X n) (D : ℕ) (ok : Fin V → X → Prop)

abbrev Mode (D : ℕ) := Bool × Fin (D+1)

def weight (n j : ℕ) (p : Mode D) := (1/4 : ℝ) ^ cost n j p.1 p.2

def entry (x : X) (l : Fin V) (p : Mode D) : ℝ := by
  classical
  exact if w.Escape (ok l) x p.1 p.2 then weight D n (w.layer x) p else 0

def slack (x : X) (l : Fin V) := -least (fun p => -w.entry D ok x l p)

def dictionary (V D n j : ℕ) : Finset (Values V) :=
  Finset.univ.image (fun f : Fin V → Option (Mode D) => fun l => (f l).elim 0 (weight D n j))

def states (j : ℕ) : Finset (Values V) := by
  classical
  exact (dictionary V D n j).filter (fun y => n ≤ j ∧ y = 0 ∨ ∃ x, w.layer x = j ∧ w.slack D ok x = y)

end OAI.Geometry.Hirsch.Layer.World
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Emissions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

variable {X A : Type} {L k V D : ℕ}

namespace World

variable (w : World X (L*(k+2)))

def site (x : X) : Fin L :=
  ⟨w.layer x / (k+2),(Nat.div_lt_iff_lt_mul (by omega)).mpr (w.bound x)⟩

def Away (t : Fin L) (d : Bool) (x : X) := if d then t < w.site x else w.site x < t

structure Emissions (A : Type) (D : ℕ) where
  emit : X → Option A
  micro : ∀ (s : Fin L) (j : Fin k) x, w.layer x = Layer.micro s j → ∃ i, emit x = some i
  escape : ∀ x i, emit x = some i → ∀ d, w.Escape (fun y => emit y = some i → w.site y = w.site x) x d D

end World

namespace Bundles

variable (code : Bundles L V)

structure Separates : Prop where
  index : ∀ s t i j a b, code.label s i a = code.label t j b → i = j
  separates : ∀ e : code.Contest, ∀ s, e.1 ≠ s →
    ∃ l, code.member e l ∧ ∀ a, code.label s e.2.1 a ≠ l

def avoids {w : World X (L*(k+2))} (p : w.Emissions code.idx D) (l : Fin V) (x : X) :=
  ∀ i, p.emit x = some i → ∀ a, code.label (w.site x) i a ≠ l

end Bundles
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Tags
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.Geometry.Hirsch.Layer

variable {X A : Type} [Fintype X] [Fintype A] {L b r : ℕ}

def numbering (X : Type) [Fintype X] (x : X) := (Fintype.equivFin X x).val

def factor (X : Type) [Fintype X] (r : ℕ) := (r+1)*(Fintype.card X+1)^r+1

abbrev Digits (r b : ℕ) := Fin (r+1) → Fin b

def digits (hh : L ≤ b^(r+1)) : Fin L ↪ Digits r b :=
  (Fin.castLEEmb (show L ≤ Fintype.card (Digits r b) by simpa [Digits] using hh)).trans
    (Fintype.equivFin _).symm.toEmbedding

def evaluation (y : Digits r b) (x : X) := ∑ j, (numbering X x)^j.val * (y j).val

theorem evaluation_bound (y : Digits r b) (x : X) : evaluation y x < factor X r * b := by
  have hb : 0 < b := (y 0).pos
  have hx : numbering X x ≤ Fintype.card X + 1 := by
    have hh := (Fintype.equivFin X x).isLt
    unfold numbering
    omega
  unfold evaluation factor
  calc
    _ ≤ ∑ _ : Fin (r+1), (Fintype.card X+1)^r * b := by
      apply Finset.sum_le_sum
      intro j _
      exact Nat.mul_le_mul ((Nat.pow_le_pow_left hx _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))) (y j).isLt.le
    _ = (r+1)*(Fintype.card X+1)^r*b := by simp [mul_assoc]
    _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) hb

abbrev Labels (A X : Type) [Fintype X] (r b : ℕ) := A × X × Fin (factor X r * b)

def tagCode (A : Type) [Fintype A] (game : Arena X (2^r)) (hh : L ≤ b^(r+1)) :
    Bundles L (Fintype.card (Labels A X r b)) where
  r := r
  X := X
  idx := A
  game := game
  label s i x := Fintype.equivFin _ (i,x,⟨evaluation (digits hh s) x,evaluation_bound ..⟩)
  unique _ _ _ _ _ he := by
    have h := (Fintype.equivFin (Labels A X r b)).injective he
    exact ⟨congrArg Prod.fst h,congrArg (fun z => z.2.1) h⟩

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Palette
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.Geometry.Hirsch.Layer

def PaletteTheorem : Prop :=
  ∀ m : ℕ, 0 < m → ∀ threshold : ℕ, ∃ b D : ℕ, 2 ≤ b ∧ threshold ≤ b ∧
    ∀ k, 0 < k → Nonempty ((World.free (b^m*(k+2))).Emissions (Fin b) D)

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Law
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer

structure Law (Ω : Type) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace Law

variable {Ω I : Type} [Fintype Ω] (p : Law Ω)

def prob (e : Ω → Prop) := ∑ x, if e x then p.mass x else 0

theorem positive (e : Ω → Prop) : 0 ≤ p.prob e :=
  Finset.sum_nonneg (fun x _ => by split <;> simp [p.nonneg])

theorem mono {e f : Ω → Prop} (h : ∀ x, e x → f x) : p.prob e ≤ p.prob f := by
  apply Finset.sum_le_sum
  intro x _
  by_cases hh : e x
  · simp [hh,h x hh]
  · simp [hh]; split <;> simp [p.nonneg]

theorem certain {e : Ω → Prop} (h : ∀ x, e x) : p.prob e = 1 := by simp [prob,h,p.total]

theorem neg (e : Ω → Prop) : p.prob (fun x => ¬e x) = 1 - p.prob e := by
  rw [eq_sub_iff_add_eq,prob,prob,← Finset.sum_add_distrib,← p.total]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hh : e x <;> simp [hh]

theorem union [Fintype I] (e : I → Ω → Prop) :
    p.prob (fun x => ∃ i, e i x) ≤ ∑ i, p.prob (e i) := by
  unfold prob
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  have hn : ∀ i, 0 ≤ if e i x then p.mass x else 0 := fun i => by split <;> simp [p.nonneg]
  split
  · rename_i h
    obtain ⟨i,hi⟩ := h
    simpa [hi] using Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
  · exact Finset.sum_nonneg (fun j _ => hn j)

variable [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]

def product (ps : ∀ i, Law (X i)) : Law (∀ i, X i) where
  mass x := ∏ i, (ps i).mass (x i)
  nonneg x := Finset.prod_nonneg (fun i _ => (ps i).nonneg (x i))
  total := by rw [← Fintype.prod_sum]; simp [total]

theorem independent (ps : ∀ i, Law (X i)) (e : ∀ i, X i → Prop) :
    (product ps).prob (fun x => ∀ i, e i (x i)) = ∏ i, (ps i).prob (e i) := by
  unfold prob
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hh : ∀ i, e i (x i)
  · simp [hh,product]
  · obtain ⟨i,hi⟩ := not_forall.mp hh
    simp only [hh,↓reduceIte]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

def copies (p : Law Ω) (n : ℕ) : Law (Fin n → Ω) := product (fun _ => p)

end Law
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Hitting
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical Filter
open scoped Topology

namespace OAI.Geometry.Hirsch.Layer.Law

variable {Ω : Type} [Fintype Ω] (p : Law Ω) (c : ℕ)

def Hits (h : ℕ) (sample : Fin ((2*c)^h) → Fin h → Ω) : Prop :=
  ∀ P : Fin h → Set Ω, (∀ i, (c : ℝ)⁻¹ ≤ p.prob (· ∈ P i)) → ∃ j, ∀ i, sample j i ∈ P i

end OAI.Geometry.Hirsch.Layer.Law
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Grid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.Geometry.Hirsch.Layer.World

variable {X : Type} {n : ℕ} (w : World X n)

def Blank (width : ℕ) (x : X) := width ∣ w.layer x ∨ width ∣ w.layer x + 1

def block (width : ℕ) (x : X) := w.layer x / width

theorem parent (width base : ℕ) (x : X) :
    w.block (width*base) x = w.block width x / base := (Nat.div_div_eq_div_mul ..).symm

theorem same_step {width : ℕ} {x : X} (hl : w.live x) (hn : ¬w.Blank width x) (d : Bool) :
    w.block width (w.step x d) = w.block width x := by
  have hs : ∀ a : ℕ, ¬ width ∣ a+1 → (a+1)/width = a/width := by
    intro a ha
    exact Nat.succ_div_of_not_dvd ha
  cases d
  · unfold block
    have hw := w.west x hl
    rw [← hw]
    exact (hs _ (fun h => hn (Or.inl (hw ▸ h)))).symm
  · unfold block
    rw [w.east x hl]
    exact hs _ (fun h => hn (Or.inr h))

def digit (width base : ℕ) [NeZero base] (x : X) : Fin base :=
  ⟨w.block width x % base,Nat.mod_lt _ (NeZero.pos base)⟩

structure Potential {Ω : Type} [Fintype Ω] (p : Law Ω) (chance D width base : ℕ) where
  sets : X → Set Ω
  dense : ∀ x, ¬w.Blank width x → (chance : ℝ)⁻¹ ≤ p.prob (· ∈ sets x)
  path : ∀ x, w.Blank width x → ∀ a : Ω, ∃ j ≠ w.block width x,
    w.Walk (fun y => w.block (width*base) y = w.block (width*base) x ∧
      (a ∈ sets y → w.block width y = j))
      (fun y => ¬w.live y ∨ w.Blank (width*base) y) x false D

end OAI.Geometry.Hirsch.Layer.World
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Multiscale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.Geometry.Hirsch.Layer.World

variable {X Ω : Type} [Fintype Ω] {D base bits chance h k : ℕ} [NeZero base] [NeZero bits]
  {p : Law Ω} {w : World X (base^h*(k+2))}

def width (base k i : ℕ) := base^i*(k+2)

def Hierarchy (w : World X (base^h*(k+2))) (p : Law Ω) (chance D : ℕ) :=
  ∀ i : Fin h, w.Potential p chance D (width base k i) base

abbrev Address (base bits : ℕ) := Fin base ↪ (Fin bits → Bool)

def read (w : World X (base^h*(k+2))) (key : Address base bits) (i : Fin h) (x : X) :=
  key (w.digit (width base k i) base x)

namespace Hierarchy

variable (seq : Hierarchy w p chance D) (key : Address base bits) (x : X) (tuple : Fin h → Ω)

def Excludes (mask : Fin h → Fin bits) (low : ℕ) (y : X) :=
  w.Blank (k+2) y ∨ ∃ i : Fin h, low ≤ i.val ∧
    (tuple i ∉ (seq i).sets y ∨ w.read key i y (mask i) ≠ w.read key i x (mask i))

end Hierarchy
end OAI.Geometry.Hirsch.Layer.World
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Primary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Filter

namespace OAI.Geometry.Hirsch.Layer

namespace World

variable {X Ω : Type} [Fintype Ω] {D base bits chance h k : ℕ} [NeZero base] [NeZero bits]
  {p : Law Ω} {w : World X (base^h*(k+2))}

abbrev Color (chance bits h : ℕ) := Fin ((2*chance)^h) × (Fin h → Fin bits × Bool)

end World

def PrimaryLemma : Prop :=
  ∀ m : ℕ, 0 < m → ∃ b bits chance D : ℕ, 2 ≤ b ∧ 0 < bits ∧ 0 < chance ∧
    b^m ≤ 2^bits ∧ (2*chance)*(bits*2) ≤ b ∧
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Law Ω), ∀ (X : Type) n (w : World X n) width,
      3 ≤ width → Nonempty (w.Potential p chance D width (b^m))

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Mean
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Law

variable {Ω I : Type} [Fintype Ω] (p : Law Ω)

def mean (f : Ω → ℝ) := ∑ x, p.mass x * f x

def ind (a : Prop) : ℝ := if a then 1 else 0

theorem ind_nonneg (a : Prop) : 0 ≤ ind a := by unfold ind; split <;> norm_num

@[simp] theorem ind_mul (a b : Prop) : ind a * ind b = ind (a ∧ b) := by
  by_cases h : a <;> simp [ind,h]

@[simp] theorem ind_sq (a : Prop) : ind a ^ 2 = ind a := by rw [pow_two,ind_mul,and_self]

theorem mean_mono {f g : Ω → ℝ} (hh : ∀ x, f x ≤ g x) : p.mean f ≤ p.mean g :=
  Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hh x) (p.nonneg x))

theorem mean_congr {f g : Ω → ℝ} (hh : ∀ x, f x = g x) : p.mean f = p.mean g := congrArg p.mean (funext hh)

theorem eq_prob {e f : Ω → Prop} (hh : ∀ x, e x ↔ f x) : p.prob e = p.prob f :=
  congrArg p.prob (funext fun x => propext (hh x))

@[simp] theorem mean_ind (e : Ω → Prop) : p.mean (fun x => ind (e x)) = p.prob e := by
  simp [mean,ind,prob,mul_ite]

@[simp] theorem mean_const (a : ℝ) : p.mean (fun _ => a) = a := by simp [mean,← Finset.sum_mul,p.total]

theorem mean_add (f g : Ω → ℝ) : p.mean (fun x => f x + g x) = p.mean f + p.mean g := by
  simp [mean,mul_add,Finset.sum_add_distrib]

theorem mean_scale (a : ℝ) (f : Ω → ℝ) : p.mean (fun x => a * f x) = a * p.mean f := by
  simp [mean,mul_left_comm,Finset.mul_sum]

theorem mean_sum (s : Finset I) (f : I → Ω → ℝ) :
    p.mean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, p.mean (f i) := by
  simp only [mean,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem mean_comm (f : Ω → Ω → ℝ) : p.mean (fun x => p.mean (f x)) = p.mean (fun y => p.mean (fun x => f x y)) := by
  simp only [mean,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem mean_kernel (a : Ω → ℝ) (f : Ω → Ω → ℝ) :
    p.mean (fun y => a y * p.mean (fun x => f x y)) = p.mean (fun x => p.mean (fun y => a y * f x y)) := by
  rw [p.mean_comm (fun x y => a y * f x y)]
  simp only [mean_scale]

theorem restricted_le {e : Ω → Prop} {f : Ω → ℝ} {a : ℝ} (hh : ∀ x, e x → f x ≤ a) :
    p.mean (fun x => ind (e x) * f x) ≤ a * p.prob e := by
  rw [← mean_ind,← mean_scale]
  exact p.mean_mono fun x => by by_cases h : e x <;> simp [ind,h,hh]

theorem restricted_ge {e : Ω → Prop} {f : Ω → ℝ} {a : ℝ} (hh : ∀ x, e x → a ≤ f x) :
    a * p.prob e ≤ p.mean (fun x => ind (e x) * f x) := by
  rw [← mean_ind,← mean_scale]
  exact p.mean_mono fun x => by by_cases h : e x <;> simp [ind,h,hh]

theorem transfer (bad e : Ω → Prop) (kernel : Ω → Ω → ℝ) {u C : ℝ} (hu : 0 < u) (hc : 0 < C)
    (lower : ∀ x, bad x → u ≤ p.mean (fun y => ind (e y)*kernel x y))
    (upper : ∀ x, bad x → p.mean (fun z => ind (bad z)*p.mean (fun y => kernel x y*kernel z y)) ≤ C) :
    u^2 * p.prob bad ≤ C * p.prob e := by
  let F := fun y => p.mean (fun x => ind (bad x)*kernel x y)
  have aux : ∀ a : Ω → ℝ, p.mean (fun y => a y * F y) =
      p.mean (fun x => ind (bad x) * p.mean (fun y => a y * kernel x y)) := by
    intro a
    unfold F
    rw [mean_kernel]
    apply p.mean_congr; intro x
    rw [← mean_scale]
    exact p.mean_congr (fun _ => by ring)
  have h₁ : u * p.prob bad ≤ p.mean (fun y => ind (e y) * F y) := by
    rw [aux]; exact p.restricted_ge lower
  have h₂ : p.mean (fun y => F y * F y) ≤ C * p.prob bad := by
    rw [aux]
    apply p.restricted_le
    intro x hx
    simp_rw [mul_comm (F _) (kernel _ _)]
    rw [aux]
    exact upper x hx
  have hb := p.mean_mono (fun y => show 2*u*C*(ind (e y)*F y) ≤ u^2*(F y*F y) + C^2*ind (e y) by
    by_cases he : e y <;> simp only [ind,he,↓reduceIte] <;> nlinarith [sq_nonneg (u*F y-C),sq_nonneg (u*F y)])
  rw [mean_scale,mean_add,mean_scale,mean_scale,mean_ind] at hb
  apply le_of_mul_le_mul_left _ hc
  linarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*u*C by positivity),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg u)]

end OAI.Geometry.Hirsch.Layer.Law
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Pins
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer

variable {Ω I : Type} [Fintype Ω] [DecidableEq I]

structure Pins (p : Law Ω) (I : Type) where
  rate : ℝ
  pos : 0 < rate
  success : Ω → Finset I
  prob : ∀ s : Finset I, p.prob (fun x => s ⊆ success x) = rate^s.card

namespace Pins

open Law

variable {p : Law Ω} (pins : Pins p I)

def weight (s : Finset I) := pins.rate^s.card

omit [DecidableEq I] in
theorem positive (s : Finset I) : 0 < pins.weight s := pow_pos pins.pos _

theorem weight_union {s t : Finset I} (hd : Disjoint s t) :
    pins.weight (s ∪ t) = pins.weight s * pins.weight t := by
  simp [weight,Finset.card_union_of_disjoint hd,pow_add]

theorem weight_inter (s t : Finset I) :
    pins.weight (s ∪ t) * pins.weight (s ∩ t) = pins.weight s * pins.weight t := by
  simp [weight,← pow_add,Finset.card_union_add_card_inter]

def joint (e : Ω → Prop) (s : Finset I) := p.prob (fun x => e x ∧ s ⊆ pins.success x)

def given (e : Ω → Prop) (s : Finset I) := pins.joint e s / pins.weight s

def density (s : Finset I) (x : Ω) := (pins.weight s)⁻¹ * ind (s ⊆ pins.success x)

omit [DecidableEq I] in
theorem resolve (e : Ω → Prop) (s : Finset I) :
    p.mean (fun x => ind (e x) * pins.density s x) = pins.given e s := by
  simp_rw [density,mul_left_comm (ind _) (pins.weight s)⁻¹,ind_mul]
  rw [mean_scale,mean_ind,inv_mul_eq_div]; rfl

theorem overlap (s t : Finset I) : p.mean (fun x => pins.density s x * pins.density t x) =
    (pins.weight (s ∩ t))⁻¹ := by
  have he : ∀ x, pins.density s x * pins.density t x =
      (pins.weight s * pins.weight t)⁻¹ * ind (s ∪ t ⊆ pins.success x) := by
    intro x
    simp only [density,Finset.union_subset_iff,← ind_mul,mul_inv_rev]
    ring
  rw [p.mean_congr he,mean_scale,mean_ind,pins.prob,← pins.weight_inter]
  change (_ * _)⁻¹ * pins.weight (s ∪ t) = _
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel₀ (pins.positive _).ne',mul_one]

theorem cross {P S : Finset I} (sub : S ⊆ P) {bad : Ω → Prop} {more : Ω → Finset I}
    (present : ∀ x, bad x → P ∪ more x ⊆ pins.success x) {R : Finset I} (hr : Disjoint P R) :
    p.mean (fun z => ind (bad z) * p.mean (fun y =>
      pins.density (S ∪ R) y * pins.density (S ∪ more z) y)) ≤
        (2 : ℝ)^R.card * (pins.weight P / pins.weight S) := by
  let f := fun J z => (pins.weight (S ∪ J))⁻¹ * ind (P ∪ J ⊆ pins.success z)
  have hn : ∀ J z, 0 ≤ f J z := fun J z => mul_nonneg (inv_nonneg.mpr (pins.positive _).le) (ind_nonneg _)
  have bound : ∀ z, ind (bad z) * p.mean (fun y =>
      pins.density (S ∪ R) y * pins.density (S ∪ more z) y) ≤ ∑ J ∈ R.powerset, f J z := by
    intro z
    by_cases hz : bad z
    swap
    · simp only [ind,hz,↓reduceIte,zero_mul]
      exact Finset.sum_nonneg (fun J _ => hn J z)
    let J := R ∩ more z
    have he : (S ∪ R) ∩ (S ∪ more z) = S ∪ J := by ext; simp [J]; tauto
    have hj : P ∪ J ⊆ pins.success z :=
      (Finset.union_subset_union_right Finset.inter_subset_right).trans (present z hz)
    have hmem : J ∈ R.powerset := Finset.mem_powerset.mpr Finset.inter_subset_left
    apply le_trans _ (Finset.single_le_sum (fun j _ => hn j z) hmem)
    rw [pins.overlap,he]
    simp [f,ind,hz,hj]
  have value : ∀ J ∈ R.powerset, p.mean (f J) = pins.weight P / pins.weight S := by
    intro J hJ
    have hd := hr.mono_right (Finset.mem_powerset.mp hJ)
    simp only [f,mean_scale,mean_ind,pins.prob]
    change (pins.weight (S ∪ J))⁻¹ * pins.weight (P ∪ J) = _
    rw [pins.weight_union hd,pins.weight_union (hd.mono_left sub),inv_mul_eq_div,
      mul_div_mul_right _ _ (pins.positive J).ne']
  apply (p.mean_mono bound).trans_eq
  rw [mean_sum,Finset.sum_congr rfl value]
  simp

theorem conditional_tail {P S : Finset I} (sub : S ⊆ P) (e : Ω → Prop) (K : ℕ) {u : ℝ} (hu : 0 < u) :
    u^2 * pins.given (fun x => ∃ R : Finset I, Disjoint P R ∧ R.card ≤ K ∧ R ⊆ pins.success x ∧
      u ≤ pins.given e (S ∪ R)) P ≤ (2 : ℝ)^K * pins.given e S := by
  let success := fun x (R : Finset I) => Disjoint P R ∧ R.card ≤ K ∧ R ⊆ pins.success x ∧
    u ≤ pins.given e (S ∪ R)
  let bad := fun x => (∃ R, success x R) ∧ P ⊆ pins.success x
  have hex : ∀ x, ∃ R, bad x → success x R := by
    intro x
    by_cases hx : bad x
    · obtain ⟨R,hR⟩ := hx.1; exact ⟨R,fun _ => hR⟩
    · exact ⟨∅,fun h => (hx h).elim⟩
  choose R hR using hex
  let C := (2 : ℝ)^K * (pins.weight P / pins.weight S)
  have hr := div_pos (pins.positive P) (pins.positive S)
  have hc : 0 < C := mul_pos (by positivity) hr
  have test := p.transfer bad (fun y => e y ∧ S ⊆ pins.success y)
    (fun x => pins.density (S ∪ R x)) hu hc
  have h : u^2 * p.prob bad ≤ C * pins.joint e S := by
    apply test
    · intro x hx
      apply (hR _ hx).2.2.2.trans_eq
      rw [← pins.resolve]
      apply p.mean_congr
      intro y
      by_cases hy : S ⊆ pins.success y
      · simp [hy]
      · simp [density,ind,Finset.union_subset_iff,hy]
    · intro x hx
      apply (pins.cross sub (fun z hz => Finset.union_subset hz.2 (hR z hz).2.2.1) (hR x hx).1).trans
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hR x hx).2.1) hr.le
  change u^2 * (p.prob bad / pins.weight P) ≤ (2 : ℝ)^K * (pins.joint e S / pins.weight S)
  rw [← mul_div_assoc,div_le_iff₀ (pins.positive P)]
  exact h.trans_eq (by unfold C; ring)

end Pins
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Screens
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer

variable {Ω I : Type} [Fintype Ω]

theorem Law.either (p : Law Ω) (e f : Ω → Prop) :
    p.prob (fun x => e x ∨ f x) ≤ p.prob e + p.prob f := by
  unfold prob
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases he : e x <;> by_cases hf : f x <;> simp [he,hf,p.nonneg]

structure Thresholds (K : ℕ) where
  value : ℕ → ℝ
  positive : ∀ j, 0 < value j
  mono : Monotone value
  ratio : ∀ j < K, value j ≤ value (j+1)^2 * value K

namespace Pins

open Law

variable {p : Law Ω} (pins : Pins p I)

def cond (s : Finset I) : Law Ω where
  mass x := p.mass x * pins.density s x
  nonneg x := mul_nonneg (p.nonneg x) (mul_nonneg (inv_nonneg.mpr (pins.positive _).le) (ind_nonneg _))
  total := by
    change p.mean (pins.density s) = 1
    unfold density
    rw [mean_scale,mean_ind,pins.prob]
    exact inv_mul_cancel₀ (pins.positive s).ne'

@[simp] theorem cond_prob (e : Ω → Prop) (s : Finset I) : (pins.cond s).prob e = pins.given e s := by
  rw [← resolve,← mean_ind]
  unfold mean
  exact Finset.sum_congr rfl fun _ _ => by dsimp only [cond] <;> ring

variable {K : ℕ} (thr : Thresholds K) (e : Ω → Prop)

def Compatible (P : Finset I) : Prop :=
  ∀ S ⊆ P, S.card ≤ K → pins.given e S ≤ thr.value S.card

def Screen (x : Ω) : Prop := ¬e x ∧ pins.Compatible thr e (pins.success x)

theorem passes {x : Ω} (hs : pins.Screen thr e x) {P : Finset I} (hp : P ⊆ pins.success x) :
    pins.Compatible thr e P := fun _ hh => hs.2 _ (hh.trans hp)

theorem screen_cost {P : Finset I} (hk : P.card ≤ K) (hp : pins.Compatible thr e P) :
    pins.given (fun x => ¬pins.Screen thr e x) P ≤ (1 + (4 : ℝ)^K) * thr.value K := by
  let T := ↥P.powerset
  let bad := fun (S : T) (x : Ω) => S.val.card < K ∧ ∃ R : Finset I, Disjoint P R ∧ R.card ≤ K ∧
    R ⊆ pins.success x ∧ thr.value (S.val.card+1) ≤ pins.given e (S.val ∪ R)
  let q := pins.cond P
  have bound : ∀ S, q.prob (bad S) ≤ (2 : ℝ)^K * thr.value K := by
    intro S
    have hsub := Finset.mem_powerset.mp S.property
    by_cases hs : S.val.card < K
    swap
    · simp [bad,hs,Law.prob,(thr.positive K).le]
    let u := thr.value (S.val.card+1)
    have hu := thr.positive (S.val.card+1)
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hu)
    have hh := pins.conditional_tail hsub e K hu
    simp only [bad,hs,true_and,q,cond_prob]
    calc
      _ ≤ (2 : ℝ)^K * pins.given e S.val := hh
      _ ≤ (2 : ℝ)^K * (u^2 * thr.value K) := mul_le_mul_of_nonneg_left
        ((hp S.val hsub hs.le).trans (thr.ratio _ hs)) (by positivity)
      _ = _ := by unfold u; ring
  have cover : ∀ x, ¬pins.Screen thr e x → e x ∨ ∃ S, bad S x := by
    intro x hx
    by_cases he : e x
    · exact .inl he
    right
    have hn : ¬pins.Compatible thr e (pins.success x) := fun h => hx ⟨he,h⟩
    unfold Compatible at hn
    push Not at hn
    obtain ⟨J,hj,hk',hh⟩ := hn
    let S := J ∩ P
    have sub : S ⊆ P := Finset.inter_subset_right
    have proper : S ⊂ J := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.inter_subset_left,fun eq => hh.not_ge (hp J (eq ▸ sub) hk')⟩
    have hl := Finset.card_lt_card proper
    have join : S ∪ (J \ P) = J := by ext; simp [S]; tauto
    refine ⟨⟨S,Finset.mem_powerset.mpr sub⟩,hl.trans_le hk',J \ P,?_,
      (Finset.card_le_card Finset.sdiff_subset).trans hk',Finset.sdiff_subset.trans hj,?_⟩
    · exact Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h').2 h
    · rw [join]
      exact (thr.mono hl).trans hh.le
  have hc : (Fintype.card T : ℝ) ≤ 2^K := by
    simp only [T,Fintype.card_coe,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) hk
  have cost : q.prob (fun x => ∃ S, bad S x) ≤ (4 : ℝ)^K * thr.value K := by
    calc
      _ ≤ ∑ S, q.prob (bad S) := q.union bad
      _ ≤ ∑ _ : T, (2 : ℝ)^K * thr.value K := Finset.sum_le_sum fun i _ => bound i
      _ ≤ 2^K * (2^K * thr.value K) := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc (mul_nonneg (by positivity) (thr.positive K).le)
      _ = _ := by rw [← mul_assoc,← mul_pow]; norm_num
  have low : q.prob e ≤ thr.value K := by
    rw [show q = pins.cond P from rfl,cond_prob]
    exact (hp _ Finset.Subset.rfl hk).trans (thr.mono hk)
  rw [← cond_prob]
  exact (q.mono cover).trans ((q.either _ _).trans (by linarith))

end Pins
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_CutPaths
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer

abbrev Trial (I : Type) := Set (List I)

namespace Trial

variable {I Z : Type} (place : I → Z)

def Hit (s : Finset I) (path : List I) := ∃ g ∈ path, g ∈ s

def Covers (paths : Trial I) (s : Finset I) := ∀ path ∈ paths, Hit s path

def Minimal (paths : Trial I) (s : Finset I) := ∀ t ⊂ s, ¬paths.Covers t

def Refines (p q : Trial I) := ∀ s, q.Covers s → p.Covers s

def Transfers (short long : Trial I) (next : I → Trial I) :=
  ∀ pre g rest, pre ++ g :: rest ∈ short → ∀ s, long.Covers s → ¬Hit s pre → g ∉ s → (next g).Covers s

def keysAt (path : List I) (sites : Finset Z) := path.toFinset.filter (fun g => place g ∈ sites)

def Bounded (paths : Trial I) (e : ℕ) := ∀ path ∈ paths, ∀ j, (keysAt place path {j}).card ≤ e

variable {place} {s t : Finset I} {paths : Trial I} {path : List I}

theorem Hit.mono (hh : Hit s path) (hs : s ⊆ t) : Hit t path := by
  obtain ⟨g,hg,hm⟩ := hh
  exact ⟨g,hg,hs hm⟩

theorem Covers.mono (hc : paths.Covers s) (hs : s ⊆ t) : paths.Covers t := fun l hl => (hc l hl).mono hs

theorem Covers.nonempty (hc : paths.Covers s) (hn : paths.Nonempty) : s.Nonempty := by
  obtain ⟨l,hl⟩ := hn
  obtain ⟨g,_,hg⟩ := hc l hl
  exact ⟨g,hg⟩

theorem missed (hn : ¬paths.Covers s) : ∃ path ∈ paths, ¬Hit s path := by
  unfold Covers at hn
  push Not at hn
  exact hn

theorem Hit.first (hh : Hit s path) : ∃ pre g rest, path = pre ++ g :: rest ∧ ¬Hit s pre ∧ g ∈ s := by
  induction path with
  | nil => simp [Hit] at hh
  | cons g rest ih =>
    by_cases hg : g ∈ s
    · exact ⟨[],g,rest,rfl,by simp [Hit],hg⟩
    · have hr : Hit s rest := by simpa [Hit,hg] using hh
      obtain ⟨pre,j,tail,rfl,hn,hj⟩ := ih hr
      exact ⟨g :: pre,j,tail,rfl,by simpa [Hit,hg] using hn,hj⟩

theorem Minimal.essential (hm : paths.Minimal s) (hc : paths.Covers s) {g : I} (hg : g ∈ s) :
    ∃ pre rest, pre ++ g :: rest ∈ paths ∧ ¬ Hit s pre := by
  obtain ⟨path,hp,hn⟩ := missed (hm _ (Finset.erase_ssubset hg))
  obtain ⟨pre,j,rest,rfl,hpre,hj⟩ := (hc path hp).first
  have : j = g := by
    by_contra h
    exact hn ⟨j,by simp,Finset.mem_erase.mpr ⟨h,hj⟩⟩
  subst j
  exact ⟨pre,rest,hp,hpre⟩

@[simp] theorem mem_at {sites : Finset Z} {g : I} :
    g ∈ keysAt place path sites ↔ g ∈ path ∧ place g ∈ sites := by simp [keysAt]

theorem Bounded.sites {e : ℕ} (hb : paths.Bounded place e) (hp : path ∈ paths) (sites : Finset Z) :
    (keysAt place path sites).card ≤ sites.card * e := by
  induction sites using Finset.induction_on with
  | empty => simp [keysAt]
  | @insert j sites hj ih =>
    have he : keysAt place path (insert j sites) = keysAt place path sites ∪ keysAt place path {j} := by
      ext; simp; tauto
    rw [he,Finset.card_insert_of_notMem hj,add_mul,one_mul]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add ih (hb _ hp _))

structure Tests (place : I → Z) (e d : ℕ) where
  short : Trial I
  long : Trial I
  next : I → Trial I
  refines : short.Refines long
  transfer : short.Transfers long next
  shortBound : short.Bounded place e
  nextBound : ∀ g, (next g).Bounded place d

namespace Tests

variable {e d : ℕ} (tests : Tests place e d)

def Available (a : Finset I) :=
  ∀ g ∈ a, ∃ path ∈ tests.next g, ∀ j ∈ path, j ∈ a → place j = place g

def Branches (a : Finset I) (K M : ℕ) :=
  ∀ s ⊆ a, s.card < K → ¬tests.short.Covers s →
    ∃ choices : Finset I, choices.card ≤ M ∧ ∀ t ⊆ a, s ⊆ t → tests.long.Covers t →
      ∃ g ∈ choices, g ∈ t ∧ g ∉ s

theorem branch {a : Finset I} (ha : tests.Available a) (K : ℕ) :
    tests.Branches a K (K*e+1+d) := by
  intro s hsa hK hmiss
  obtain ⟨path,hp,hn⟩ := missed hmiss
  let sites := s.image place
  let first := keysAt place path sites
  have hs : sites.card ≤ K := Finset.card_image_le.trans hK.le
  have hsize : first.card ≤ K*e := (tests.shortBound.sites hp sites).trans (Nat.mul_le_mul_right _ hs)
  have avoid : ∀ g ∈ path, g ∉ s := fun g hg hm => hn ⟨g,hg,hm⟩
  by_cases hh : Hit (a \ first) path
  swap
  · refine ⟨first,by omega,fun t ht _ hc => ?_⟩
    obtain ⟨g,hg,hg'⟩ := tests.refines _ hc _ hp
    exact ⟨g,by_contra (fun h => hh ⟨g,hg,Finset.mem_sdiff.mpr ⟨ht hg',h⟩⟩),hg',avoid g hg⟩
  obtain ⟨pre,g,rest,he,hpre,hg⟩ := hh.first
  have hp' : g ∈ path := by simp [he]
  obtain ⟨hga,hnf⟩ := Finset.mem_sdiff.mp hg
  have free : place g ∉ sites := fun h => hnf (mem_at.mpr ⟨hp',h⟩)
  obtain ⟨tail,ht,hallow⟩ := ha g hga
  let extra := keysAt place tail {place g}
  have hex : extra.card ≤ d := tests.nextBound g tail ht _
  refine ⟨insert g (first ∪ extra),?_,fun t hta _ hc => ?_⟩
  · have := Finset.card_insert_le g (first ∪ extra)
    have := Finset.card_union_le first extra
    omega
  by_cases hgf : ∃ j ∈ first, j ∈ t
  · obtain ⟨j,hj,hm⟩ := hgf
    exact ⟨j,by simp [hj],hm,avoid j (mem_at.mp hj).1⟩
  by_cases hgt : g ∈ t
  · exact ⟨g,by simp,hgt,avoid g hp'⟩
  have sub : t ⊆ a \ first := fun j hj => Finset.mem_sdiff.mpr ⟨hta hj,fun h => hgf ⟨j,h,hj⟩⟩
  obtain ⟨j,hj,hm⟩ := tests.transfer _ _ _ (he ▸ hp) t hc (fun h => hpre (h.mono sub)) hgt tail ht
  have hsite := hallow j hj (hta hm)
  have hj' : j ∈ extra := mem_at.mpr ⟨hj,Finset.mem_singleton.mpr hsite⟩
  refine ⟨j,by simp [hj'],hm,fun h => ?_⟩
  exact free (hsite ▸ Finset.mem_image_of_mem _ h)

end Tests
end Trial
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_CutSearch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Trial.Tests

variable {I Z : Type} {place : I → Z} {e d K M : ℕ} {tests : Tests place e d} {a : Finset I}

def Frontier (tests : Tests place e d) (a : Finset I) (K : ℕ) (start : Finset I)
    (leaves : Finset (Finset I)) :=
  (∀ s ∈ leaves, (s ⊆ a ∧ s.card ≤ K) ∧ (s.card = K ∨ tests.short.Covers s)) ∧
    ∀ t ⊆ a, start ⊆ t → tests.long.Covers t → ∃ s ∈ leaves, s ⊆ t

theorem Branches.search (hb : tests.Branches a K M) (k : ℕ) (s : Finset I)
    (hs : s ⊆ a) (hk : s.card + k = K) :
    ∃ leaves, leaves.card ≤ (M+1)^k ∧ tests.Frontier a K s leaves := by
  induction k generalizing s with
  | zero =>
    refine ⟨{s},by simp,?_,fun t _ ht _ => ⟨s,by simp,ht⟩⟩
    simpa using (show (s ⊆ a ∧ s.card ≤ K) ∧ (s.card = K ∨ tests.short.Covers s) from ⟨⟨hs,by omega⟩,.inl (by omega)⟩)
  | succ k ih =>
    by_cases hc : tests.short.Covers s
    · refine ⟨{s},by simp only [Finset.card_singleton]; exact Nat.one_le_pow _ _ (by omega),
        ?_,fun t _ ht _ => ⟨s,by simp,ht⟩⟩
      simp [hs,hc,show s.card ≤ K by omega]
    obtain ⟨choices,hm,hh⟩ := hb s hs (by omega) hc
    let opts := choices.filter (fun g => g ∈ a ∧ g ∉ s)
    have next : ∀ g : ↥opts, ∃ leaves, leaves.card ≤ (M+1)^k ∧ tests.Frontier a K (insert g.val s) leaves := by
      intro g
      obtain ⟨_,hin,hout⟩ := Finset.mem_filter.mp g.property
      apply ih _ (Finset.insert_subset hin hs)
      rw [Finset.card_insert_of_notMem hout]
      omega
    choose src hn hp using next
    refine ⟨Finset.univ.biUnion src,?_,?_,?_⟩
    · calc
        _ ≤ ∑ i, (src i).card := Finset.card_biUnion_le
        _ ≤ ∑ _ : ↥opts, (M+1)^k := Finset.sum_le_sum fun i _ => hn i
        _ ≤ (M+1)^(k+1) := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul,pow_succ']
          apply Nat.mul_le_mul_right
          exact ((Finset.card_filter_le ..).trans hm).trans (by omega)
    · intro u hu
      obtain ⟨g,_,hu⟩ := Finset.mem_biUnion.mp hu
      exact (hp g).1 _ hu
    · intro t ht hst hl
      obtain ⟨g,hg,hgt,hgs⟩ := hh _ ht hst hl
      let opt : ↥opts := ⟨g,Finset.mem_filter.mpr ⟨hg,ht hgt,hgs⟩⟩
      obtain ⟨u,hu,hs⟩ := (hp opt).2 t ht (Finset.insert_subset hgt hst) hl
      exact ⟨u,Finset.mem_biUnion.mpr ⟨opt,Finset.mem_univ _,hu⟩,hs⟩

def capacity (K e d : ℕ) := (K*e+1+d+1)^K

theorem Available.frontier (ha : tests.Available a) (K : ℕ) :
    ∃ leaves, leaves.card ≤ capacity K e d ∧ tests.Frontier a K ∅ leaves :=
  (tests.branch ha K).search K ∅ (Finset.empty_subset _) (by simp)

def Listed (tests : Tests place e d) (K : ℕ) (s : Finset I) :=
  s.card ≤ K ∧ tests.long.Covers s ∧ tests.short.Minimal s

theorem Frontier.includes {leaves : Finset (Finset I)} (hf : tests.Frontier a K ∅ leaves)
    {s : Finset I} (hs : tests.Listed K s) (ha : s ⊆ a) : s ∈ leaves := by
  obtain ⟨t,ht,hsub⟩ := hf.2 s ha (Finset.empty_subset _) hs.2.1
  suffices t = s from this ▸ ht
  rcases (hf.1 t ht).2 with he | hc
  · exact Finset.eq_of_subset_of_card_le hsub (he ▸ hs.1)
  · exact by_contra (fun hn => hs.2.2 t (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hn⟩) hc)

theorem Available.multiplicity (ha : tests.Available a) {list : Finset (Finset I)}
    (hl : ∀ s ∈ list, tests.Listed K s ∧ s ⊆ a) : list.card ≤ capacity K e d := by
  obtain ⟨leaves,hc,hf⟩ := ha.frontier K
  exact (Finset.card_le_card fun s hs => hf.includes (hl _ hs).1 (hl _ hs).2).trans hc

end OAI.Geometry.Hirsch.Layer.Trial.Tests
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_CutMass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer

variable {Ω I Z : Type} [Fintype Ω] {p : Law Ω}

namespace Law

theorem union_finset (p : Law Ω) (s : Finset I) (e : I → Ω → Prop) :
    p.prob (fun x => ∃ i ∈ s, e i x) ≤ ∑ i ∈ s, p.prob (e i) := by
  have hh := p.union (fun i : ↥s => e i.val)
  rw [Finset.sum_coe_sort s (fun i => p.prob (e i))] at hh
  simpa only [Subtype.exists,exists_prop] using hh

theorem count (p : Law Ω) (s : Finset I) (e : I → Ω → Prop) :
    ∑ i ∈ s, p.prob (e i) = p.mean (fun x => ((s.filter (fun i => e i x)).card : ℝ)) := by
  simp_rw [← mean_ind]
  rw [← mean_sum]
  apply p.mean_congr
  intro x
  simp [ind]

theorem multiplicity (p : Law Ω) (s : Finset I) (e : I → Ω → Prop) (event : Ω → Prop) {M : ℕ}
    (hb : ∀ x, (s.filter (fun i => e i x)).card ≤ M)
    (he : ∀ i ∈ s, ∀ x, e i x → event x) :
    ∑ i ∈ s, p.prob (e i) ≤ M * p.prob event := by
  rw [count,← mean_ind,← mean_scale]
  apply p.mean_mono
  intro x
  by_cases hx : event x
  · simpa [ind,hx] using hb x
  · have hzero : s.filter (fun i => e i x) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun i hi hh => hx (he i hi x hh))
    simp [ind,hx,hzero]

end Law

namespace Pins

variable (pins : Pins p I)

def mass (family : Finset (Finset I)) := ∑ s ∈ family, pins.weight s

theorem mass_nonneg (family : Finset (Finset I)) : 0 ≤ pins.mass family :=
  Finset.sum_nonneg fun _ _ => (pins.positive _).le

theorem mass_mono {a b : Finset (Finset I)} (h : a ⊆ b) : pins.mass a ≤ pins.mass b :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => (pins.positive _).le

theorem mass_split (s : Finset (Finset I)) (P : Finset I → Prop) [DecidablePred P] :
    pins.mass (s.filter P) + pins.mass (s.filter fun t => ¬P t) = pins.mass s :=
  Finset.sum_filter_add_sum_filter_not ..

theorem extra (s a : Finset I) (hn : ∀ i ∈ a, i ∉ s) :
    p.prob (fun x => s ⊆ pins.success x ∧ ∃ i ∈ a, i ∈ pins.success x) ≤
      a.card * pins.rate * pins.weight s := by
  calc
    _ ≤ p.prob (fun x => ∃ i ∈ a, insert i s ⊆ pins.success x) :=
      p.mono (fun _ ⟨hs,i,hi,hm⟩ => ⟨i,hi,Finset.insert_subset hm hs⟩)
    _ ≤ ∑ i ∈ a, p.prob (fun x => insert i s ⊆ pins.success x) := p.union_finset ..
    _ = ∑ _ ∈ a, pins.rate * pins.weight s := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [pins.prob,Finset.card_insert_of_notMem (hn i hi),pow_succ']
      rfl
    _ = _ := by simp [mul_assoc]

end Pins

namespace Trial

variable {place : I → Z} {K e d : ℕ} {tests : Tests place e d}

structure Gates (pins : Pins p I) (place : I → Z) (K : ℕ) (gamma alpha : ℝ) where
  pass : Ω → Finset I
  pinned : ∀ x, pass x ⊆ pins.success x
  bad : I → Ω → Prop
  screen : ∀ x g, g ∈ pass x → ¬bad g x
  possible : ∀ s : Finset I, s.card ≤ K → (∃ x, s ⊆ pass x) →
    gamma * pins.weight s ≤ p.prob (fun x => s ⊆ pass x)
  compatible : ∀ x g, g ∈ pass x → ∀ s ⊆ pass x, s.card ≤ K → pins.given (bad g) s ≤ alpha

namespace Gates

variable {pins : Pins p I} {gamma alpha : ℝ} (gate : Gates pins place K gamma alpha)

def Serves (tests : Tests place e d) :=
  ∀ x g, ¬gate.bad g x → ∃ path ∈ tests.next g, ∀ j ∈ path, j ∈ gate.pass x → place j = place g

theorem Serves.available {gate : Gates pins place K gamma alpha} (hs : gate.Serves tests) (x : Ω) :
    tests.Available (gate.pass x) := fun g hg => hs x g (gate.screen _ _ hg)

def ListAt (tests : Tests place e d) (family : Finset (Finset I)) :=
  ∀ s ∈ family, tests.Listed K s ∧ ∃ x, s ⊆ gate.pass x

variable {gate} {family : Finset (Finset I)}

theorem ListAt.sub {sub : Finset (Finset I)} (hl : gate.ListAt tests family) (hs : sub ⊆ family) :
    gate.ListAt tests sub := fun s hh => hl s (hs hh)

theorem ListAt.estimate {Γ : Type} [Fintype Γ] (hl : gate.ListAt tests family) (hs : gate.Serves tests)
    (q : Law Γ) (original : Γ → Ω) (hit : Finset I → Γ → Prop) (event : Γ → Prop)
    (lower : ∀ s ∈ family, gamma * pins.weight s ≤ q.prob (hit s))
    (pass : ∀ s ∈ family, ∀ x, hit s x → s ⊆ gate.pass (original x))
    (implies : ∀ s ∈ family, ∀ x, hit s x → event x) :
    gamma * pins.mass family ≤ (Tests.capacity K e d : ℝ) * q.prob event := by
  rw [Pins.mass,Finset.mul_sum]
  apply (Finset.sum_le_sum lower).trans
  apply q.multiplicity _ _ _ _ implies
  intro x
  apply (hs.available (original x)).multiplicity
  intro s hh
  obtain ⟨hf,hx⟩ := Finset.mem_filter.mp hh
  exact ⟨(hl _ hf).1,pass s hf x hx⟩

theorem ListAt.bound (hl : gate.ListAt tests family) (hs : gate.Serves tests) (event : Ω → Prop)
    (implies : ∀ s ∈ family, ∀ x, s ⊆ gate.pass x → event x) :
    gamma * pins.mass family ≤ (Tests.capacity K e d : ℝ) * p.prob event :=
  hl.estimate hs p id (fun s x => s ⊆ gate.pass x) event
    (fun s hf => gate.possible _ (hl s hf).1.1 (hl s hf).2) (fun _ _ _ h => h) implies

end Gates
end Trial
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_CutLinks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Trial.Gates

variable {Ω I Z : Type} [Fintype Ω] {p : Law Ω} {place : I → Z} {K e d : ℕ}
  {tests : Tests place e d} {pins : Pins p I} {gamma alpha : ℝ}

structure Resample (gate : Gates pins place K gamma alpha) (site : Z) where
  Resp : Type
  [finite : Fintype Resp]
  law : Law Resp
  before : Resp → Ω
  after : Resp → Ω
  marginal : ∀ E, law.prob (fun x => E (after x)) = p.prob E
  fixed : ∀ x g, place g ≠ site → (g ∈ pins.success (before x) ↔ g ∈ pins.success (after x))
  extra : ∀ (s : Finset I) (f : Ω → Finset I) (N : ℕ), site ∉ s.image place →
    (∀ x, (f x).card ≤ N ∧ ∀ i ∈ f x, place i = site) →
    law.prob (fun x => s ⊆ pins.success (before x) ∧ ∃ i ∈ f (after x), i ∈ pins.success (before x)) ≤
      N * pins.rate * pins.weight s
  possible : ∀ s : Finset I, s.card ≤ K → (∃ x, s ⊆ gate.pass x) →
    gamma * pins.weight s ≤ law.prob (fun x => s ⊆ gate.pass (before x) ∧
      ∀ i ∈ s, place i ≠ site → i ∈ gate.pass (after x))

attribute [instance] Resample.finite

variable {gate : Gates pins place K gamma alpha} {family : Finset (Finset I)}
  (hl : gate.ListAt tests family) (hs : gate.Serves tests) (s : Finset I)

include hl hs in
theorem ListAt.foreign {g : I} (change : gate.Resample (place g))
    (fresh : place g ∉ s.image place) (contains : ∀ t ∈ family, s ⊆ t)
    (some : ∃ t ∈ family, g ∈ t) (transfer : ∀ t ∈ family, g ∉ t → (tests.next g).Covers t) :
    gamma * pins.mass family ≤ (Tests.capacity K e d : ℝ) * (alpha + (d+1)*pins.rate) * pins.weight s := by
  have hex : ∀ x, ∃ f : Finset I, (f.card ≤ d+1 ∧ ∀ i ∈ f, place i = place g) ∧
      (¬gate.bad g x → ∀ t ∈ family, (∀ i ∈ t, place i ≠ place g → i ∈ gate.pass x) →
        ∃ i ∈ f, i ∈ t) := by
    intro x
    by_cases hb : gate.bad g x
    · exact ⟨∅,by simp,fun h => (h hb).elim⟩
    obtain ⟨path,hp,hh⟩ := hs x g hb
    refine ⟨insert g (keysAt place path {place g}),⟨?_,?_⟩,fun _ t ht hpass => ?_⟩
    · exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right (tests.nextBound g _ hp _) 1)
    · simp
    · by_cases hg : g ∈ t
      · exact ⟨g,by simp,hg⟩
      obtain ⟨i,hi,hit⟩ := transfer t ht hg path hp
      have eq : place i = place g := by_contra fun hn => hn (hh i hi (hpass i hit hn))
      exact ⟨i,by simp [hi,eq],hit⟩
  choose f hsize hf using hex
  let A := fun x => gate.bad g (change.after x) ∧ s ⊆ pins.success (change.after x)
  let B := fun x => s ⊆ pins.success (change.before x) ∧ ∃ i ∈ f (change.after x), i ∈ pins.success (change.before x)
  have ha : change.law.prob A ≤ alpha * pins.weight s := by
    obtain ⟨t,ht,hgt⟩ := some
    obtain ⟨⟨hk,_,_⟩,x,hx⟩ := hl _ ht
    have hc := gate.compatible x g (hx hgt) s ((contains _ ht).trans hx)
      ((Finset.card_le_card (contains _ ht)).trans hk)
    have he : change.law.prob A = pins.joint (gate.bad g) s :=
      change.marginal (fun x => gate.bad g x ∧ s ⊆ pins.success x)
    rw [he]
    exact (div_le_iff₀ (pins.positive s)).mp hc
  have hb : change.law.prob B ≤ (d+1)*pins.rate*pins.weight s := by
    simpa only [Nat.cast_add,Nat.cast_one] using change.extra s f (d+1) fresh hsize
  let hit := fun (t : Finset I) x => t ⊆ gate.pass (change.before x) ∧
    ∀ i ∈ t, place i ≠ place g → i ∈ gate.pass (change.after x)
  have key : gamma * pins.mass family ≤ (Tests.capacity K e d : ℝ) * change.law.prob (fun x => A x ∨ B x) := by
    apply hl.estimate hs change.law change.before hit _
      (fun t ht => change.possible t (hl _ ht).1.1 (hl _ ht).2) (fun _ _ _ hh => hh.1)
    intro t ht x hh
    have pin := hh.1.trans (gate.pinned _)
    have fixed := (contains _ ht).trans pin
    by_cases bad : gate.bad g (change.after x)
    · left
      refine ⟨bad,fun i hi => (change.fixed _ _ ?_).mp (fixed hi)⟩
      exact fun he => fresh (Finset.mem_image.mpr ⟨i,hi,he⟩)
    · obtain ⟨i,hi,hmem⟩ := hf _ bad t ht hh.2
      exact .inr ⟨fixed,i,hi,pin hmem⟩
  rw [mul_assoc]
  exact key.trans (mul_le_mul_of_nonneg_left ((change.law.either A B).trans (by linarith)) (by positivity))

include hl hs in
theorem ListAt.link (change : ∀ z, Nonempty (gate.Resample z)) (ha : 0 ≤ alpha)
    (contains : ∀ t ∈ family, s ⊂ t) :
    gamma * pins.mass family ≤ (Tests.capacity K e d : ℝ) *
      (alpha + (K*e+d+1)*pins.rate) * pins.weight s := by
  have hp := pins.pos
  have hw := pins.positive s
  by_cases hn : family.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp only [Pins.mass,Finset.sum_empty,mul_zero]
    positivity
  obtain ⟨t,ht⟩ := hn
  have hk := (Finset.card_lt_card (contains _ ht)).trans_le (hl _ ht).1.1
  obtain ⟨path,hpath,hmiss⟩ := missed ((hl _ ht).1.2.2 _ (contains _ ht))
  let a := keysAt place path (s.image place)
  have hsize : a.card ≤ K*e := (tests.shortBound.sites hpath _).trans
    (Nat.mul_le_mul_right _ (Finset.card_image_le.trans hk.le))
  let P := fun t : Finset I => ∃ i ∈ a, i ∈ t
  let left := family.filter P
  let right := family.filter (fun t => ¬P t)
  have hl₁ : gate.ListAt tests left := hl.sub (Finset.filter_subset ..)
  have hl₂ : gate.ListAt tests right := hl.sub (Finset.filter_subset ..)
  have h₁ : gamma * pins.mass left ≤ (Tests.capacity K e d : ℝ) * (K*e*pins.rate*pins.weight s) := by
    let E := fun x => s ⊆ pins.success x ∧ ∃ i ∈ a, i ∈ pins.success x
    have hh : gamma * pins.mass left ≤ (Tests.capacity K e d : ℝ) * p.prob E := by
      apply hl₁.bound hs
      intro t ht x hx
      obtain ⟨ht,i,hi,hm⟩ := Finset.mem_filter.mp ht
      exact ⟨(contains _ ht).subset.trans (hx.trans (gate.pinned _)),i,hi,gate.pinned _ (hx hm)⟩
    apply hh.trans
    gcongr
    apply (pins.extra s a (fun i hi hm => hmiss ⟨i,(mem_at.mp hi).1,hm⟩)).trans
    gcongr
    exact_mod_cast hsize
  have h₂ : gamma * pins.mass right ≤ (Tests.capacity K e d : ℝ) * (alpha+(d+1)*pins.rate)*pins.weight s := by
    by_cases hn : right.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simp only [Pins.mass,Finset.sum_empty,mul_zero]
      positivity
    let pool := right.biUnion id
    have incl : ∀ t ∈ right, t ⊆ pool := fun t ht _ hi => Finset.mem_biUnion.mpr ⟨t,ht,hi⟩
    obtain ⟨u,hu⟩ := hn
    obtain ⟨pre,g,rest,he,hpre,hg⟩ := ((tests.refines _ (hl₂ _ hu).1.2.1 _ hpath).mono (incl u hu)).first
    obtain ⟨v,hv,hg⟩ := Finset.mem_biUnion.mp hg
    have fresh : place g ∉ s.image place := fun h =>
      (Finset.mem_filter.mp hv).2 ⟨g,mem_at.mpr ⟨by simp [he],h⟩,hg⟩
    exact hl₂.foreign hs s (Classical.choice (change _)) fresh
      (fun t ht => (contains _ (Finset.mem_filter.mp ht).1).subset) ⟨v,hv,hg⟩
      (fun t ht hn => tests.transfer _ _ _ (he ▸ hpath) t (hl₂ _ ht).1.2.1
        (fun h => hpre (h.mono (incl t ht))) hn)
  rw [← pins.mass_split family P,mul_add]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end OAI.Geometry.Hirsch.Layer.Trial.Gates
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_CutLoss
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer

variable {Ω I J : Type} [Fintype Ω] {p : Law Ω} (pins : Pins p I)

namespace Pins

theorem mass_cover (src : Finset (Finset I)) (indices : Finset J) (sets : J → Finset (Finset I))
    (covered : ∀ s ∈ src, ∃ j ∈ indices, s ∈ sets j) :
    pins.mass src ≤ ∑ j ∈ indices, pins.mass (sets j) := by
  calc
    _ ≤ ∑ s ∈ src, ∑ j ∈ indices, if s ∈ sets j then pins.weight s else 0 := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨j,hj,hm⟩ := covered s hs
      let f := fun i => if s ∈ sets i then pins.weight s else 0
      have hn : ∀ i ∈ indices, 0 ≤ f i := fun _ _ => by unfold f; split <;> simp [(pins.positive s).le]
      simpa [f,hm] using Finset.single_le_sum hn hj
    _ ≤ _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.sum_filter]
      exact pins.mass_mono (fun _ h => (Finset.mem_filter.mp h).2)

theorem mass_union (a b : Finset (Finset I)) : pins.mass (a ∪ b) ≤ pins.mass a + pins.mass b := by
  have he := Finset.sum_union_inter (s₁ := a) (s₂ := b) (f := pins.weight)
  exact (le_add_of_nonneg_right (pins.mass_nonneg (a ∩ b))).trans_eq he

end Pins

namespace Trial

theorem plateau (paths : ℕ → Trial I) {s : Finset I} {k : ℕ} (hk : s.card ≤ k)
    (hc : (paths (k+1)).Covers s) :
    ∃ j ≤ k, ∃ t ⊆ s, (paths (j+1)).Covers t ∧ (paths j).Minimal t := by
  induction k generalizing s with
  | zero =>
    refine ⟨0,le_rfl,s,Finset.Subset.rfl,hc,fun u hu => ?_⟩
    have := Finset.card_lt_card hu
    omega
  | succ k ih =>
    by_cases hm : (paths (k+1)).Minimal s
    · exact ⟨k+1,le_rfl,s,Finset.Subset.rfl,hc,hm⟩
    unfold Minimal at hm
    push Not at hm
    obtain ⟨u,hu,huc⟩ := hm
    obtain ⟨j,hj,t,ht,hc,hm⟩ := ih (by have := Finset.card_lt_card hu; omega) huc
    exact ⟨j,by omega,t,ht.trans hu.subset,hc,hm⟩

variable {pins} {Z : Type} {place : I → Z} {K e d : ℕ} {gamma alpha : ℝ}

namespace Gates

variable (gate : Gates pins place K gamma alpha)

def Possible (s : Finset I) := ∃ x, s ⊆ gate.pass x

def cuts [Fintype I] (short long : Trial I) :=
  Finset.univ.filter fun s : Finset I => s.card ≤ K ∧ long.Covers s ∧ short.Minimal s ∧ gate.Possible s

@[simp] theorem mem_cuts [Fintype I] {short long : Trial I} {s : Finset I} :
    s ∈ gate.cuts short long ↔ s.card ≤ K ∧ long.Covers s ∧ short.Minimal s ∧ gate.Possible s := by
  simp [cuts]

theorem listed [Fintype I] (tests : Tests place e d) :
    gate.ListAt tests (gate.cuts tests.short tests.long) := by
  intro s hs
  obtain ⟨hk,hc,hm,hp⟩ := gate.mem_cuts.mp hs
  exact ⟨⟨hk,hc,hm⟩,hp⟩

structure Bounds (family : Finset (Finset I)) (M A : ℝ) : Prop where
  mass : pins.mass family ≤ M
  possible : ∀ s ∈ family, s.card ≤ K ∧ gate.Possible s
  link : ∀ s, pins.mass (family.filter (s ⊂ ·)) ≤ A*pins.weight s

variable {gate} {M A : ℝ} {family : Finset (Finset I)}

theorem bounds [Fintype I] {tests : Tests place e d} (hs : gate.Serves tests)
    (hg : 0 < gamma) (ha : 0 ≤ alpha) (change : ∀ z, Nonempty (gate.Resample z))
    {U : ℝ} (cap : p.prob (fun x => tests.long.Covers (gate.pass x)) ≤ U)
    (hM : (Tests.capacity K e d : ℝ)*U ≤ gamma*M)
    (hA : (Tests.capacity K e d : ℝ)*(alpha+(K*e+d+1)*pins.rate) ≤ gamma*A) :
    gate.Bounds (gate.cuts tests.short tests.long) M A := by
  have hl := gate.listed tests
  refine ⟨?_,fun s hh => ⟨(hl s hh).1.1,(hl s hh).2⟩,fun s => ?_⟩
  · apply le_of_mul_le_mul_left _ hg
    exact (hl.bound hs _ (fun t ht _ hx => (hl t ht).1.2.1.mono hx)).trans
      ((mul_le_mul_of_nonneg_left cap (by positivity)).trans hM)
  · apply le_of_mul_le_mul_left _ hg
    rw [← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right hA (pins.positive s).le)
    exact (hl.sub (Finset.filter_subset ..)).link hs s change ha (fun _ hh => (Finset.mem_filter.mp hh).2)

theorem Bounds.key (hb : gate.Bounds family M A) (g : I) :
    pins.mass (family.filter (g ∈ ·)) ≤ (1+A)*pins.rate := by
  let one : Finset I := {g}
  have hsub : family.filter (g ∈ ·) ⊆ {one} ∪ family.filter (one ⊂ ·) := by
    intro t ht
    obtain ⟨ht,hg⟩ := Finset.mem_filter.mp ht
    by_cases he : t = one
    · simp [he]
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨ht,Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hg,Ne.symm he⟩⟩)
  apply (pins.mass_mono hsub).trans
  apply (pins.mass_union ..).trans
  have hh := hb.link one
  have he : pins.weight one = pins.rate := by simp [one,Pins.weight]
  rw [he] at hh
  have : pins.mass {one} = pins.rate := by simp [Pins.mass,he]
  linarith

theorem Bounds.loss [Fintype I] (hb : gate.Bounds family M A) (ha : 0 ≤ A) (paths : ℕ → Trial I)
    (bound : ∀ j ≤ K, pins.mass (gate.cuts (paths j) (paths (j+1))) ≤ M) :
    pins.mass (family.filter fun s => ¬(paths (K+1)).Minimal s) ≤ (K+1)*A*M := by
  let cuts := fun j => gate.cuts (paths j) (paths (j+1))
  let hits := fun j => family.filter fun s => ∃ t ∈ cuts j, t ⊂ s
  have one : ∀ j ≤ K, pins.mass (hits j) ≤ A*M := by
    intro j hj
    calc
      _ ≤ ∑ t ∈ cuts j, pins.mass (family.filter (t ⊂ ·)) := by
        apply pins.mass_cover
        intro s hs
        obtain ⟨hs,t,ht,hts⟩ := Finset.mem_filter.mp hs
        exact ⟨t,ht,Finset.mem_filter.mpr ⟨hs,hts⟩⟩
      _ ≤ ∑ t ∈ cuts j, A*pins.weight t := Finset.sum_le_sum fun t _ => hb.link t
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (bound j hj) ha
  calc
    _ ≤ ∑ j ∈ Finset.range (K+1), pins.mass (hits j) := by
      apply pins.mass_cover
      intro s hs
      obtain ⟨hs,hm⟩ := Finset.mem_filter.mp hs
      obtain ⟨hk,x,hx⟩ := hb.possible _ hs
      unfold Minimal at hm
      push Not at hm
      obtain ⟨u,hu,hc⟩ := hm
      obtain ⟨j,hj,t,ht,hc,hm⟩ := plateau paths ((Finset.card_le_card hu.subset).trans hk) hc
      have hts : t ⊂ s := lt_of_le_of_lt ht hu
      exact ⟨j,Finset.mem_range.mpr (by omega),Finset.mem_filter.mpr ⟨hs,t,gate.mem_cuts.mpr
        ⟨(Finset.card_le_card hts.subset).trans hk,hc,hm,x,hts.subset.trans hx⟩,hts⟩⟩
    _ ≤ ∑ _ ∈ Finset.range (K+1), A*M :=
      Finset.sum_le_sum fun j hj => one j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ = _ := by simp [mul_assoc]

end Gates
end Trial
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_CutOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Trial

variable {I : Type} {s t : Finset I}

theorem Hit.append_left {p q : List I} (hh : Hit s p) : Hit s (p ++ q) := by
  obtain ⟨g,hg,hm⟩ := hh
  exact ⟨g,List.mem_append_left _ hg,hm⟩

def Before (paths : Trial I) (s t : Finset I) :=
  ∀ pre g rest, pre ++ g :: rest ∈ paths → g ∈ t → Hit s pre

theorem Before.missed {paths : Trial I} (hb : paths.Before s t) {pre tail : List I}
    (hh : pre ++ tail ∈ paths) (hn : ¬Hit s pre) : ¬Hit t pre := by
  intro hit
  obtain ⟨a,g,b,rfl,_,hg⟩ := hit.first
  exact hn (hb a g (b ++ tail) (by simpa using hh) hg).append_left

def Falls (rank : I → ℕ) (next : I → Trial I) :=
  ∀ g path, path ∈ next g → ∀ j ∈ path, rank j < rank g

theorem Falls.older {rank : I → ℕ} {next : I → Trial I} (hf : Falls rank next) {g : I}
    (hc : (next g).Covers s) (hm : (next g).Minimal s) : ∀ j ∈ s, rank j < rank g := by
  intro j hj
  obtain ⟨pre,rest,hp,_⟩ := hm.essential hc hj
  exact hf _ _ hp j (by simp)

structure Core (rank : I → ℕ) where
  short : Trial I
  long : Trial I
  paths : Trial I
  near : I → Trial I
  far : I → Trial I
  inhabited : short.Nonempty
  includes : short ⊆ paths
  refines : short.Refines long
  transfer : paths.Transfers long far
  nested : ∀ g, (near g).Refines (far g)
  falls : Falls rank near

namespace Core

variable {rank : I → ℕ} (core : Core rank)

def Cut (s : Finset I) := core.long.Covers s ∧ core.short.Minimal s

def Good (s t : Finset I) :=
  Disjoint s t ∧ (∀ g ∈ s, (core.near g).Minimal t) ∧ (∀ g ∈ t, (core.near g).Minimal s)

def Newer (s t : Finset I) := core.Good s t ∧ core.paths.Before s t ∧
  ∀ g ∈ s, (core.far g).Covers t ∧ ∀ j ∈ t, rank j < rank g

variable {core}

theorem Good.symm (hg : core.Good s t) : core.Good t s := ⟨hg.1.symm,hg.2.2,hg.2.1⟩

theorem Good.at_key (hg : core.Good s t) (ht : core.Cut t) {pre rest : List I} {g : I}
    (hp : pre ++ g :: rest ∈ core.paths) (hm : g ∈ s) (hn : ¬Hit t pre) :
    (core.far g).Covers t ∧ ∀ j ∈ t, rank j < rank g := by
  have hc := core.transfer _ _ _ hp _ ht.1 hn (Finset.disjoint_left.mp hg.1 hm)
  exact ⟨hc,core.falls.older (core.nested g _ hc) (hg.2.1 g hm)⟩

theorem Good.newer (hg : core.Good s t) (hs : core.Cut s) (ht : core.Cut t)
    (hn : ¬core.paths.Before t s) : core.Newer s t := by
  unfold Before at hn
  push Not at hn
  obtain ⟨pre,g,rest,hp,hm,hn⟩ := hn
  have hb := (hg.at_key ht hp hm hn).2
  have first : core.paths.Before s t := by
    intro a j b hh hj
    by_contra hmiss
    exact (hb j hj).not_gt ((hg.symm.at_key hs hh hj hmiss).2 g hm)
  refine ⟨hg,first,fun j hj => ?_⟩
  obtain ⟨a,b,hh,hmiss⟩ := hs.2.essential (core.refines _ hs.1) hj
  have hf := core.includes hh
  exact hg.at_key ht hf hj (first.missed hf hmiss)

theorem Good.order (hg : core.Good s t) (hs : core.Cut s) (ht : core.Cut t) :
    core.Newer s t ∨ core.Newer t s := by
  by_cases hf : core.paths.Before t s
  swap
  · exact .inl (hg.newer hs ht hf)
  right
  apply hg.symm.newer ht hs
  intro hb
  obtain ⟨path,hp⟩ := core.inhabited
  obtain ⟨pre,g,rest,he,hn,hm⟩ := (core.refines _ hs.1 _ hp).first
  have hh := core.includes (he ▸ hp)
  exact hb.missed hh hn (hf _ _ _ hh hm)

end Core
end OAI.Geometry.Hirsch.Layer.Trial
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_PairWeight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Pins

variable {Ω I : Type} [Fintype Ω] {p : Law Ω} (pins : Pins p I)
  {A B C D : Finset (Finset I)}

abbrev Relation (I : Type) := Finset I → Finset I → Prop

def pairMass (A B : Finset (Finset I)) (P : Relation I) :=
  ∑ s ∈ A, pins.weight s * pins.mass (B.filter (P s))

theorem pair_mono {P Q : Relation I} (ha : A ⊆ C) (hb : B ⊆ D) (hp : ∀ s ∈ A, ∀ t ∈ B, P s t → Q s t) :
    pins.pairMass A B P ≤ pins.pairMass C D Q := by
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg ha (f := fun s =>
    pins.weight s * pins.mass (D.filter (Q s))) (fun _ _ _ => mul_nonneg (pins.positive _).le (pins.mass_nonneg _)))
  apply Finset.sum_le_sum
  intro s hs
  apply mul_le_mul_of_nonneg_left _ (pins.positive s).le
  apply pins.mass_mono
  intro t ht
  obtain ⟨ht',h⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨hb ht',hp _ hs _ ht' h⟩

theorem pair_flip (A B : Finset (Finset I)) (P : Relation I) :
    pins.pairMass A B (fun s t => P t s) = pins.pairMass B A P := by
  simp only [pairMass,mass,Finset.sum_filter,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem pair_or (A B : Finset (Finset I)) (P Q : Relation I) :
    pins.pairMass A B (fun s t => P s t ∨ Q s t) ≤ pins.pairMass A B P + pins.pairMass A B Q := by
  unfold pairMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (pins.positive s).le
  exact (pins.mass_mono (by intro t ht; simpa [and_or_left] using ht)).trans (pins.mass_union ..)

theorem pair_full (A B : Finset (Finset I)) :
    pins.pairMass A B (fun _ _ => True) = pins.mass A * pins.mass B := by
  simp [pairMass,mass,Finset.sum_mul]

theorem pair_bound {P : Relation I} {M : ℝ} (hh : ∀ s ∈ A, pins.mass (B.filter (P s)) ≤ M) :
    pins.pairMass A B P ≤ pins.mass A * M := by
  rw [mass,Finset.sum_mul]
  exact Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hh s hs) (pins.positive _).le

theorem pair_exists {P : Relation I} {M : ℝ} (hh : pins.mass A * M < pins.pairMass A B P) :
    ∃ s ∈ A, M < pins.mass (B.filter (P s)) := by
  by_contra! hn
  exact hh.not_ge (pins.pair_bound hn)

theorem pair_exception {P : Relation I} (A B : Finset (Finset I)) :
    pins.mass (A.filter fun s => ∀ t ∈ B, P s t) * pins.mass B ≤ pins.pairMass A B P := by
  rw [← pair_full]
  exact pins.pair_mono (Finset.filter_subset ..) Finset.Subset.rfl
    (fun _ hs t ht _ => (Finset.mem_filter.mp hs).2 t ht)

end OAI.Geometry.Hirsch.Layer.Pins

namespace OAI.Geometry.Hirsch.Layer.Trial.Core

variable {Ω I : Type} [Fintype Ω] {p : Law Ω} (pins : Pins p I)
  {rank : I → ℕ} (core : Core rank) (list : Finset (Finset I))

def Fails (s t : Finset I) := ∃ g ∈ s, g ∈ t ∨ ¬(core.near g).Minimal t

theorem bad_pairs {K : ℕ} {loss key : ℝ} (hk : 0 ≤ key) (hl : 0 ≤ loss)
    (hsize : ∀ s ∈ list, s.card ≤ K)
    (hkey : ∀ g, pins.mass (list.filter (g ∈ ·)) ≤ key)
    (hloss : ∀ g, (∃ s ∈ list, g ∈ s) → pins.mass (list.filter fun t => ¬(core.near g).Minimal t) ≤ loss) :
    pins.pairMass list list (fun s t => ¬core.Good s t) ≤ 2*pins.mass list * (K*(key+loss)) := by
  have one : pins.pairMass list list core.Fails ≤ pins.mass list * (K*(key+loss)) := by
    apply pins.pair_bound
    intro s hs
    let f := fun g => list.filter (g ∈ ·) ∪ list.filter (fun t => ¬(core.near g).Minimal t)
    calc
      _ ≤ ∑ g ∈ s, pins.mass (f g) := by
        apply pins.mass_cover
        intro t ht
        obtain ⟨ht,g,hg,hh⟩ := Finset.mem_filter.mp ht
        exact ⟨g,hg,by simpa [f,ht] using hh⟩
      _ ≤ ∑ _ ∈ s, (key+loss) := Finset.sum_le_sum fun g hg =>
        (pins.mass_union ..).trans (add_le_add (hkey g) (hloss g ⟨s,hs,hg⟩))
      _ ≤ _ := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hsize s hs)) (add_nonneg hk hl)
  have cover : ∀ s ∈ list, ∀ t ∈ list, ¬core.Good s t → core.Fails s t ∨ core.Fails t s := by
    intro s _ t _ hn
    by_contra! hh
    apply hn
    exact ⟨Finset.disjoint_left.mpr (fun g hg ht => hh.1 ⟨g,hg,.inl ht⟩),
      fun g hg => by_contra (fun ht => hh.1 ⟨g,hg,.inr ht⟩),
      fun g hg => by_contra (fun ht => hh.2 ⟨g,hg,.inr ht⟩)⟩
  have both := (pins.pair_mono Finset.Subset.rfl Finset.Subset.rfl cover).trans
    (pins.pair_or list list core.Fails (fun s t => core.Fails t s))
  rw [pins.pair_flip list list core.Fails] at both
  linarith

theorem heavy {beta : ℝ} (hc : ∀ s ∈ list, core.Cut s)
    (hb : pins.pairMass list list (fun s t => ¬core.Good s t) ≤ beta)
    (hh : 3*beta < (pins.mass list)^2) :
    (∃ s ∈ list, pins.mass list / 3 < pins.mass (list.filter (core.Newer s))) ∧
    (∃ t ∈ list, pins.mass list / 3 < pins.mass (list.filter (fun s => core.Newer s t))) := by
  let old := fun s t => core.Newer t s
  let bad := fun s t => ¬core.Good s t
  let good := fun s t => core.Newer s t ∨ old s t
  have sub : ∀ s ∈ list, ∀ t ∈ list, True → bad s t ∨ good s t := by
    intro s hs t ht _
    by_cases hg : core.Good s t
    · exact .inr (hg.order (hc _ hs) (hc _ ht))
    · exact .inl hg
  have bound := (pins.pair_mono Finset.Subset.rfl Finset.Subset.rfl sub).trans
    ((pins.pair_or list list bad good).trans (add_le_add hb (pins.pair_or list list core.Newer old)))
  rw [pins.pair_full] at bound
  have he : pins.pairMass list list old = pins.pairMass list list core.Newer :=
    pins.pair_flip list list core.Newer
  have low : pins.mass list * (pins.mass list / 3) < pins.pairMass list list core.Newer := by linarith
  exact ⟨pins.pair_exists low,pins.pair_exists (P := old) (low.trans_eq he.symm)⟩

end OAI.Geometry.Hirsch.Layer.Trial.Core
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Thinning
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer

variable {Ω I : Type} [Fintype Ω] {p : Law Ω} (pins : Pins p I)

def Law.Independent (p : Law Ω) (a b : Ω → Prop) :=
  p.prob (fun x => a x ∧ b x) = p.prob a * p.prob b

namespace Pins

theorem family (s : Finset (Finset I)) : p.prob (fun x => ∃ t ∈ s, t ⊆ pins.success x) ≤ pins.mass s := by
  apply (p.union_finset s (fun t x => t ⊆ pins.success x)).trans_eq
  exact Finset.sum_congr rfl (fun t _ => pins.prob t)

theorem dynamic [Fintype I] (select : Ω → Finset (Finset I)) (event : Ω → Prop) (M K : ℕ)
    (count : ∀ x, (select x).card ≤ M) (size : ∀ x s, s ∈ select x → s.card = K)
    (active : ∀ x s, s ∈ select x → event x)
    (indep : ∀ s, p.Independent (fun x => s ∈ select x) (fun x => s ⊆ pins.success x)) :
    p.prob (fun x => ∃ s ∈ select x, s ⊆ pins.success x) ≤ M * p.prob event * pins.rate^K := by
  let valid := fun (s : Finset I) x => s ∈ select x
  have bound : ∑ s, p.prob (valid s) ≤ M * p.prob event := by
    apply p.multiplicity _ _ _ _ (fun s _ x hx => active x s hx)
    intro x
    simpa [valid] using count x
  calc
    _ ≤ ∑ s, p.prob (fun x => valid s x ∧ s ⊆ pins.success x) := p.union _
    _ = ∑ s, p.prob (valid s) * pins.rate^K := by
      apply Finset.sum_congr rfl
      intro s _
      rw [show p.prob _ = p.prob (valid s) * p.prob _ from indep s,pins.prob]
      by_cases he : s.card = K
      · rw [he]
      · have hn : ∀ x, ¬valid s x := fun x hx => he (size x s hx)
        simp [Law.prob,hn]
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right bound (pow_nonneg pins.pos.le _)

end Pins

namespace Trial

variable {Z : Type} {place : I → Z} {K e d : ℕ} {tests : Tests place e d}

theorem Tests.Available.sub {s t : Finset I} (ha : tests.Available s) (ht : t ⊆ s) : tests.Available t := by
  intro g hg
  obtain ⟨l,hl,hh⟩ := ha g (ht hg)
  exact ⟨l,hl,fun j hj hm => hh j hj (ht hm)⟩

namespace Gates

variable {pins} {gamma alpha : ℝ} [Fintype I] (gate : Gates pins place K gamma alpha)

structure Draw (fresh : Pins p I) where
  available : Ω → Finset I
  old : ∀ x, gate.Possible (available x)
  pin : ∀ x, available x ⊆ pins.success x
  independent : ∀ (E : Finset I → Prop) s,
    p.Independent (fun x => E (available x)) (fun x => s ⊆ fresh.success x)

namespace Draw

variable {gate} {fresh : Pins p I} (draw : gate.Draw fresh)

def thin (x : Ω) := draw.available x ∩ fresh.success x

omit [Fintype I] in
theorem pinned (x : Ω) : draw.thin x ⊆ pins.success x := Finset.inter_subset_left.trans (draw.pin x)

theorem large (hs : gate.Serves tests) :
    ∃ leaves : Finset I → Finset (Finset I),
      (∀ x, tests.Frontier (draw.available x) K ∅ (leaves (draw.available x))) ∧
      p.prob (fun x => tests.long.Covers (draw.available x) ∧
        ∃ s ∈ leaves (draw.available x), s.card = K ∧ s ⊆ fresh.success x) ≤
        Tests.capacity K e d * p.prob (fun x => tests.long.Covers (draw.available x)) * fresh.rate^K := by
  have hex : ∀ a, ∃ leaves, leaves.card ≤ Tests.capacity K e d ∧
      (gate.Possible a → tests.Frontier a K ∅ leaves) := by
    intro a
    by_cases hp : gate.Possible a
    · obtain ⟨x,hx⟩ := hp
      obtain ⟨leaves,hl,hf⟩ := ((hs.available x).sub hx).frontier K
      exact ⟨leaves,hl,fun _ => hf⟩
    · exact ⟨∅,by simp,fun hh => (hp hh).elim⟩
  choose leaves hc hf using hex
  refine ⟨leaves,fun x => hf _ (draw.old x),?_⟩
  let sel := fun a => (leaves a).filter (fun s => tests.long.Covers a ∧ s.card = K)
  apply le_trans _ (fresh.dynamic (sel ∘ draw.available) (fun x => tests.long.Covers (draw.available x)) _ K
    (fun x => (Finset.card_filter_le ..).trans (hc _)) (fun _ _ hh => (Finset.mem_filter.mp hh).2.2)
    (fun _ _ hh => (Finset.mem_filter.mp hh).2.1) (fun s => draw.independent (fun a => s ∈ sel a) s))
  exact p.mono (fun _ ⟨hh,s,hs,hk,hp⟩ => ⟨s,Finset.mem_filter.mpr ⟨hs,hh,hk⟩,hp⟩)

theorem extract (hs : gate.Serves tests) (near : Trial I) (paths : ℕ → Trial I) {loss U : ℝ}
    (lower : ∀ j ≤ K, (paths 0).Refines (paths (j+1)))
    (upper : (paths (K+1)).Refines tests.short)
    (hloss : ∀ j ≤ K, pins.mass ((gate.cuts (paths j) (paths (j+1))).filter (fun s => ¬near.Minimal s)) ≤ loss)
    (crude : p.prob (fun x => tests.long.Covers (draw.available x)) ≤ U) :
    p.prob (fun x => tests.long.Covers (draw.thin x) ∧
      ¬∃ s ∈ gate.cuts near (paths 0), s ⊆ draw.thin x) ≤ Tests.capacity K e d * U * fresh.rate^K + (K+1)*loss := by
  obtain ⟨leaves,hf,hl⟩ := draw.large hs
  let large := fun x => tests.long.Covers (draw.available x) ∧
    ∃ s ∈ leaves (draw.available x), s.card = K ∧ s ⊆ fresh.success x
  let bad := fun j => (gate.cuts (paths j) (paths (j+1))).filter (fun s => ¬near.Minimal s)
  let small := fun x => ∃ j ∈ Finset.range (K+1), ∃ s ∈ bad j, s ⊆ pins.success x
  have hb : p.prob small ≤ (K+1)*loss := by
    apply (p.union_finset (Finset.range (K+1)) (fun j x => ∃ s ∈ bad j, s ⊆ pins.success x)).trans
    calc
      _ ≤ ∑ _ ∈ Finset.range (K+1), loss := Finset.sum_le_sum fun j hj =>
        (pins.family _).trans (hloss j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      _ = _ := by simp
  have hlarge : p.prob large ≤ Tests.capacity K e d * U * fresh.rate^K := hl.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left crude (by positivity)) (pow_nonneg fresh.pos.le _))
  apply le_trans _ ((p.either large small).trans (add_le_add hlarge hb))
  apply p.mono
  rintro x ⟨hc,hn⟩
  have sub : draw.thin x ⊆ draw.available x := Finset.inter_subset_left
  obtain ⟨s,hm,hsub⟩ := (hf x).2 _ sub (Finset.empty_subset _) hc
  obtain ⟨⟨_,hk⟩,he | he⟩ := (hf x).1 s hm
  · exact .inl ⟨hc.mono sub,s,hm,he,hsub.trans Finset.inter_subset_right⟩
  · obtain ⟨j,hj,t,ht,hc',hmin⟩ := plateau paths hk (upper s he)
    have hthin := ht.trans hsub
    have hsize := (Finset.card_le_card ht).trans hk
    obtain ⟨y,hy⟩ := draw.old x
    have hp : gate.Possible t := ⟨y,(hthin.trans sub).trans hy⟩
    have hh : ¬near.Minimal t := fun h => hn ⟨t,gate.mem_cuts.mpr ⟨hsize,lower _ hj _ hc',h,hp⟩,hthin⟩
    exact .inr ⟨j,Finset.mem_range.mpr (by omega),t,Finset.mem_filter.mpr
      ⟨gate.mem_cuts.mpr ⟨hsize,hc',hmin,hp⟩,hh⟩,hthin.trans (draw.pinned x)⟩

end Draw
end Gates
end Trial
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Resampling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer

namespace Law

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ] (p : Law Ω) (q : Law Γ)

def tensor : Law (Ω × Γ) where
  mass x := p.mass x.1 * q.mass x.2
  nonneg x := mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by rw [Fintype.sum_prod_type]; simp [← Finset.mul_sum,total]

theorem tensor_mean (f : Ω × Γ → ℝ) :
    (p.tensor q).mean f = p.mean (fun x => q.mean (fun y => f (x,y))) := by
  simp only [mean,Fintype.sum_prod_type,Finset.mul_sum,tensor,mul_assoc]

theorem tensor_prob (e : Ω × Γ → Prop) :
    (p.tensor q).prob e = p.mean (fun x => q.prob (fun y => e (x,y))) := by
  simp only [← mean_ind,tensor_mean]

theorem tensor_both (e : Ω → Prop) (f : Γ → Prop) :
    (p.tensor q).prob (fun x => e x.1 ∧ f x.2) = p.prob e * q.prob f := by
  rw [← mean_ind,tensor_mean]
  simp only [← ind_mul,mean_scale,mean_ind]
  simp_rw [mul_comm _ (q.prob f)]
  rw [mean_scale,mean_ind]

theorem tensor_first (e : Ω → Prop) : (p.tensor q).prob (fun x => e x.1) = p.prob e := by
  rw [← mean_ind,tensor_mean]
  simp only [mean_const,mean_ind]

theorem preserve (f : Ω ≃ Ω) (hf : ∀ x, p.mass (f x) = p.mass x) (e : Ω → Prop) :
    p.prob (fun x => e (f x)) = p.prob e := by
  simpa only [prob,hf] using Equiv.sum_comp f (fun x => if e x then p.mass x else 0)

theorem event_loss (start stop fail : Ω → Prop) (hh : ∀ x, start x → stop x ∨ fail x) :
    p.prob start - p.prob fail ≤ p.prob stop := sub_le_iff_le_add.mpr ((p.mono hh).trans (p.either ..))

end Law

abbrev Table (Bit : Type) := Bit → Bool

namespace Table

variable {Bit Y : Type}

def Reads (s : Set Bit) (f : Table Bit → Y) := ∀ x y, Set.EqOn x y s → f x = f y

theorem Reads.mono {s t : Set Bit} {f : Table Bit → Y} (hf : Reads s f) (hs : s ⊆ t) :
    Reads t f := fun _ _ h => hf _ _ (h.mono hs)

def replace (s : Set Bit) (x y : Table Bit) : Table Bit := fun b => if b ∈ s then y b else x b

theorem Reads.replace {s : Set Bit} {f : Table Bit → Y} (hf : Reads s f) (x y) :
    f (Table.replace s x y) = f y := hf _ _ (fun _ h => by simp [Table.replace,h])

theorem Reads.keep {s : Set Bit} {f : Table Bit → Y} (hf : Reads sᶜ f) (x y) :
    f (Table.replace s x y) = f x := hf _ _ (fun b h => by simp [Table.replace,show b ∉ s from h])

def swap (s : Set Bit) (x : Table Bit × Table Bit) := (replace s x.1 x.2,replace s x.2 x.1)

theorem involution (s : Set Bit) : Function.Involutive (swap s) := by
  intro x
  ext b <;> by_cases h : b ∈ s <;> simp [swap,replace,h]

end Table

structure Coins (Bit : Type) where
  bias : Bit → ℝ
  pos : ∀ b, 0 < bias b
  le_one : ∀ b, bias b ≤ 1

namespace Coins

open Table

variable {Bit : Type} [Fintype Bit] [DecidableEq Bit] (coin : Coins Bit)

def bit (b : Bit) : Law Bool where
  mass x := if x then coin.bias b else 1-coin.bias b
  nonneg := by rintro (_ | _) <;> simp [coin.le_one,(coin.pos _).le]
  total := by simp

def law : Law (Table Bit) := Law.product coin.bit

abbrev two := coin.law.tensor coin.law

def swapped (s : Set Bit) := (involution s).toPerm (swap s)

theorem preserve (s : Set Bit) (e : Table Bit × Table Bit → Prop) :
    coin.two.prob (fun x => e (swap s x)) = coin.two.prob e := by
  apply coin.two.preserve (swapped s) _ e
  intro x
  change (∏ b, (coin.bit b).mass (Table.replace s x.1 x.2 b)) *
    (∏ b, (coin.bit b).mass (Table.replace s x.2 x.1 b)) =
    (∏ b, (coin.bit b).mass (x.1 b)) * (∏ b, (coin.bit b).mass (x.2 b))
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun b _ => by by_cases h : b ∈ s <;> simp [Table.replace,h,mul_comm])

theorem marginal (s : Set Bit) (e : Table Bit → Prop) :
    coin.two.prob (fun x => e (Table.replace s x.1 x.2)) = coin.law.prob e :=
  (coin.preserve s (fun x => e x.1)).trans (coin.law.tensor_first _ e)

theorem independent {s : Set Bit} {e f : Table Bit → Prop}
    (he : Reads sᶜ e) (hf : Reads s f) : coin.law.Independent e f := by
  unfold Law.Independent
  rw [← coin.marginal s (fun x => e x ∧ f x)]
  simp only [he.keep,hf.replace]
  exact coin.law.tensor_both _ _ _

theorem resample_both (s : Set Bit) {e f : Table Bit → Prop} (hf : Reads s f) :
    coin.two.prob (fun x => e (Table.replace s x.1 x.2) ∧ f x.1) = coin.law.prob e * coin.law.prob f := by
  rw [← coin.law.tensor_both,← coin.preserve s (fun x => e x.1 ∧ f x.2)]
  simp only [swap,hf.replace]

def All (s : Finset Bit) (x : Table Bit) := ∀ b ∈ s, x b = true

omit [Fintype Bit] [DecidableEq Bit] in
theorem reads_all (s : Finset Bit) : Reads (↑s) (All s) := fun _ _ he => propext
  ⟨fun h b hb => (he hb).symm.trans (h b hb),fun h b hb => (he hb).trans (h b hb)⟩

def weight (s : Finset Bit) := ∏ b ∈ s, coin.bias b

theorem all_prob (s : Finset Bit) : coin.law.prob (All s) = coin.weight s := by
  unfold law All
  rw [Law.independent coin.bit (fun b x => b ∈ s → x = true)]
  have he : ∀ b, (coin.bit b).prob (fun x => b ∈ s → x = true) = if b ∈ s then coin.bias b else 1 := by
    intro b
    by_cases hb : b ∈ s <;> simp [hb,bit,Law.prob]
  simp [he,weight]

end Coins
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_RawBits
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Coins

open Table

variable {Bit I Z : Type} [DecidableEq Bit] (coin : Coins Bit)

omit [DecidableEq Bit] in
theorem weight_pos (s : Finset Bit) : 0 < coin.weight s := Finset.prod_pos (fun b _ => coin.pos b)

omit [DecidableEq Bit] in
theorem weight_le (s : Finset Bit) : coin.weight s ≤ 1 :=
  Finset.prod_le_one (fun b _ => (coin.pos b).le) (fun b _ => coin.le_one b)

theorem weight_union (s t : Finset Bit) : coin.weight s * coin.weight t ≤ coin.weight (s ∪ t) := by
  have he : coin.weight (s ∪ t) * coin.weight (s ∩ t) = coin.weight s * coin.weight t :=
    Finset.prod_union_inter
  rw [← he]
  exact mul_le_of_le_one_right (coin.weight_pos _).le (coin.weight_le _)

theorem weight_many (s : Finset I) (f : I → Finset Bit) :
    ∏ i ∈ s, coin.weight (f i) ≤ coin.weight (s.biUnion f) := by
  induction s using Finset.induction_on with
  | empty => simp [weight]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.biUnion_insert]
    exact (mul_le_mul_of_nonneg_left ih (coin.weight_pos _).le).trans (coin.weight_union ..)

structure Raw (I : Type) where
  bits : I → Finset Bit
  rate : ℝ
  pos : 0 < rate
  weight : ∀ i, coin.weight (bits i) = rate
  unique : ∀ i j, i ≠ j → Disjoint (bits i) (bits j)

namespace Raw

variable {coin} (raw : coin.Raw I)

def bitsOf (s : Finset I) := s.biUnion raw.bits

theorem cost (s : Finset I) : coin.weight (raw.bitsOf s) = raw.rate^s.card := by
  unfold Coins.weight bitsOf
  rw [Finset.prod_biUnion (fun i _ j _ hn => raw.unique i j hn)]
  change (∏ i ∈ s, coin.weight (raw.bits i)) = _
  simp [raw.weight]

def inSite (place : I → Z) (site : Z) : Set Bit := {b | ∃ i, place i = site ∧ b ∈ raw.bits i}

omit [DecidableEq Bit] in
theorem belongs {place : I → Z} {site : Z} {i : I} {b : Bit} (hb : b ∈ raw.bits i) :
    b ∈ raw.inSite place site ↔ place i = site := by
  refine ⟨?_,fun h => ⟨i,h,hb⟩⟩
  rintro ⟨j,hj,hm⟩
  by_contra hn
  exact Finset.disjoint_left.mp (raw.unique i j (fun he => hn (he ▸ hj))) hb hm

variable [Fintype Bit] [Fintype I]

def successes (x : Table Bit) := Finset.univ.filter (fun i => All (raw.bits i) x)

omit [Fintype Bit] in
theorem all (s : Finset I) (x : Table Bit) : s ⊆ raw.successes x ↔ All (raw.bitsOf s) x := by
  simp only [successes,Finset.subset_iff,Finset.mem_filter,Finset.mem_univ,true_and]
  simp only [All,bitsOf,Finset.mem_biUnion]
  aesop

def pins : Pins coin.law I where
  rate := raw.rate
  pos := raw.pos
  success := raw.successes
  prob s := by rw [coin.law.eq_prob (raw.all s),coin.all_prob,raw.cost]

@[simp] theorem mem (i : I) (x : Table Bit) : i ∈ raw.pins.success x ↔ All (raw.bits i) x := by
  simp [pins,successes]

theorem reads (s : Finset I) : Reads (↑(raw.bitsOf s)) (fun x => s ⊆ raw.pins.success x) := by
  intro x y he
  exact (propext (raw.all s x)).trans ((reads_all _ _ _ he).trans (propext (raw.all s y)).symm)

theorem reads_site {place : I → Z} {site : Z} {s : Finset I} (hs : ∀ i ∈ s, place i = site) :
    Reads (raw.inSite place site) (fun x => s ⊆ raw.pins.success x) := by
  apply (raw.reads s).mono
  intro b hb
  obtain ⟨i,hi,hm⟩ := Finset.mem_biUnion.mp hb
  exact ⟨i,hs i hi,hm⟩

theorem reads_away {place : I → Z} {site : Z} {s : Finset I} (hs : ∀ i ∈ s, place i ≠ site) :
    Reads (raw.inSite place site)ᶜ (fun x => s ⊆ raw.pins.success x) := by
  apply (raw.reads s).mono
  intro b hb
  obtain ⟨i,hi,hm⟩ := Finset.mem_biUnion.mp hb
  exact fun hh => hs _ hi ((raw.belongs hm).mp hh)

variable (place : I → Z) (site : Z)

def after (x : Table Bit × Table Bit) := Table.replace (raw.inSite place site) x.1 x.2

theorem fixed (x : Table Bit × Table Bit) {g : I} (hg : place g ≠ site) :
    g ∈ raw.pins.success x.1 ↔ g ∈ raw.pins.success (raw.after place site x) := by
  have hh := (raw.reads_away (s := {g}) (place := place) (site := site) (by simp [hg])).keep x.1 x.2
  simpa only [Finset.singleton_subset_iff,after] using iff_of_eq hh.symm

theorem joint_after (s : Finset I) (event : Table Bit → Prop) :
    coin.two.prob (fun x => event (raw.after place site x) ∧ s ⊆ raw.pins.success x.1) =
      raw.pins.given event (s.filter (fun g => place g ≠ site)) * raw.pins.weight s := by
  let inside := s.filter fun g => place g = site
  let outside := s.filter fun g => place g ≠ site
  have he : outside ∪ inside = s := by ext; simp [inside,outside]; tauto
  have hd : Disjoint outside inside := Finset.disjoint_left.mpr fun _ h₁ h₂ =>
    (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  let E := fun x => event x ∧ outside ⊆ raw.pins.success x
  have eqn : ∀ x, (event (raw.after place site x) ∧ s ⊆ raw.pins.success x.1) ↔
      (E (raw.after place site x) ∧ inside ⊆ raw.pins.success x.1) := by
    intro x
    have ho := (raw.reads_away (s := outside) (fun _ hg => (Finset.mem_filter.mp hg).2)).keep x.1 x.2
    unfold E after
    rw [ho,← he,Finset.union_subset_iff,and_assoc]
  have hin := raw.reads_site (s := inside) (place := place) (site := site)
    (fun _ hg => (Finset.mem_filter.mp hg).2)
  rw [coin.two.eq_prob eqn]
  change coin.two.prob (fun x => E (Table.replace _ x.1 x.2) ∧ _) = _
  rw [coin.resample_both _ hin,raw.pins.prob]
  change raw.pins.joint event outside * raw.pins.weight inside =
    raw.pins.given event outside * raw.pins.weight s
  rw [← he,raw.pins.weight_union hd,Pins.given,← mul_assoc,div_mul_cancel₀ _ (raw.pins.positive _).ne']

end Raw
end OAI.Geometry.Hirsch.Layer.Coins
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Barriers
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Coins

open Table

variable {Bit I Z : Type} [Fintype Bit] [DecidableEq Bit] [Fintype I]
  {coin : Coins Bit} (raw : coin.Raw I) (place : I → Z) (site : Z)

theorem Raw.extra (s : Finset I) (f : Table Bit → Finset I) (N : ℕ) (hs : site ∉ s.image place)
    (hf : ∀ x, (f x).card ≤ N ∧ ∀ i ∈ f x, place i = site) :
    coin.two.prob (fun x => s ⊆ raw.pins.success x.1 ∧
      ∃ i ∈ f (raw.after place site x), i ∈ raw.pins.success x.1) ≤ N * raw.rate * raw.pins.weight s := by
  let A := raw.inSite place site
  let E := fun x : Table Bit × Table Bit => s ⊆ raw.pins.success x.1 ∧ ∃ i ∈ f x.1, i ∈ raw.pins.success x.2
  have hh : ∀ x : Table Bit × Table Bit, (s ⊆ raw.pins.success x.1 ∧
      ∃ i ∈ f (raw.after place site x), i ∈ raw.pins.success x.1) → E (swap A x) := by
    rintro x ⟨hp,i,hi,hm⟩
    have he : place i = site := (hf _).2 _ hi
    refine ⟨fun j hj => (raw.fixed place site x (fun h => hs (Finset.mem_image.mpr ⟨j,hj,h⟩))).mp (hp hj),
      i,hi,?_⟩
    rw [raw.mem] at hm ⊢
    intro b hb
    have ha : b ∈ A := ⟨i,he,hb⟩
    simpa [swap,Table.replace,ha] using hm b hb
  apply ((coin.two.mono hh).trans_eq (coin.preserve A E)).trans
  rw [Law.tensor_prob]
  have hb : ∀ x, coin.law.prob (fun y => E (x,y)) ≤ N * raw.rate * Law.ind (s ⊆ raw.pins.success x) := by
    intro x
    by_cases h : s ⊆ raw.pins.success x
    · have ht := raw.pins.extra ∅ (f x) (by simp)
      simp only [Pins.weight,Finset.card_empty,pow_zero,mul_one,Finset.empty_subset,true_and] at ht
      simp only [E,h,true_and,Law.ind,↓reduceIte,mul_one]
      exact ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hf x).1) raw.pos.le)
    · simp [E,h,Law.ind,Law.prob]
  apply (coin.law.mean_mono hb).trans_eq
  rw [Law.mean_scale,Law.mean_ind,raw.pins.prob]; rfl

structure Rules (raw : coin.Raw I) where
  barriers : I → Finset Bit
  separate : ∀ i j, Disjoint (barriers i) (raw.bits j)
  ok : I → Table Bit → Prop

namespace Rules

variable {raw place} (rule : Rules raw)

def pass (x : Table Bit) :=
  raw.pins.success x |>.filter (fun g => All (rule.barriers g) x ∧ rule.ok g x)

@[simp] theorem mem (x : Table Bit) (g : I) : g ∈ rule.pass x ↔
    g ∈ raw.pins.success x ∧ All (rule.barriers g) x ∧ rule.ok g x := Finset.mem_filter

def Compatible (place : I → Z) (s : Finset I) (g : I) :=
  (∀ j ∈ s, place j = place g) ∨ ∃ x, s ⊆ raw.pins.success x ∧ rule.ok g x

theorem Compatible.sub {rule : Rules raw} {s t : Finset I} {g : I}
    (h : rule.Compatible place s g) (ht : t ⊆ s) : rule.Compatible place t g := by
  rcases h with h | ⟨x,hx,hh⟩
  · exact .inl (fun j hj => h j (ht hj))
  · exact .inr ⟨x,ht.trans hx,hh⟩

structure Reliable (place : I → Z) (K : ℕ) (margin loss : ℝ) : Prop where
  pos : 0 < margin
  small : margin ≤ 1
  nonneg : 0 ≤ loss
  barriers : ∀ i, margin ≤ coin.weight (rule.barriers i)
  screen : ∀ g s, s.card ≤ K → rule.Compatible place s g → raw.pins.given (fun x => ¬rule.ok g x) s ≤ loss

omit [Fintype Bit] [DecidableEq Bit] [Fintype I] in
theorem barriers_keep (site : Z) (x : Table Bit × Table Bit) (g : I) :
    All (rule.barriers g) x.1 → All (rule.barriers g) (raw.after place site x) := by
  intro hh b hb
  have hn : b ∉ raw.inSite place site := by
    rintro ⟨j,_,hj⟩
    exact Finset.disjoint_left.mp (rule.separate g j) hb hj
  simpa [Raw.after,Table.replace,hn] using hh _ hb

variable {rule} {K : ℕ} {margin loss : ℝ} (hr : rule.Reliable place K margin loss)

include hr in
theorem Reliable.start {s : Finset I} (hk : s.card ≤ K) :
    margin^K * raw.pins.weight s ≤
      coin.law.prob (fun x => s ⊆ raw.pins.success x ∧ ∀ g ∈ s, All (rule.barriers g) x) := by
  let bars := s.biUnion rule.barriers
  have he : ∀ x, (s ⊆ raw.pins.success x ∧ ∀ g ∈ s, All (rule.barriers g) x) ↔
      All (bars ∪ raw.bitsOf s) x := by
    intro x
    change (s ⊆ raw.successes x ∧ _) ↔ _
    rw [raw.all]
    simp only [All,bars,Finset.mem_union,Finset.mem_biUnion]
    aesop
  rw [coin.law.eq_prob he,coin.all_prob]
  apply le_trans _ (coin.weight_union ..)
  rw [raw.cost]
  apply mul_le_mul_of_nonneg_right _ (raw.pins.positive s).le
  apply le_trans _ (coin.weight_many s rule.barriers)
  apply (pow_le_pow_of_le_one hr.pos.le hr.small hk).trans
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => hr.pos.le) (fun i _ => hr.barriers i)

end Rules
end OAI.Geometry.Hirsch.Layer.Coins
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_JointGates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Coins.Rules

variable {Bit I Z : Type} [Fintype Bit] [DecidableEq Bit] [Fintype I]
  {coin : Coins Bit} {raw : coin.Raw I} {place : I → Z} {rule : Rules raw}
  {K : ℕ} {margin loss gamma alpha : ℝ} (hr : rule.Reliable place K margin loss)
  {s : Finset I} (hk : s.card ≤ K) (hc : ∀ g ∈ s, rule.Compatible place s g)

include hr hk hc in
theorem Reliable.failures (site : Z) :
    coin.two.prob (fun x => ∃ g ∈ s, s ⊆ raw.pins.success x.1 ∧
      (¬rule.ok g x.1 ∨ ¬rule.ok g (raw.after place site x))) ≤ 2*K*loss*raw.pins.weight s := by
  let fail := fun g (x : Table Bit × Table Bit) => s ⊆ raw.pins.success x.1 ∧
    (¬rule.ok g x.1 ∨ ¬rule.ok g (raw.after place site x))
  have each : ∀ g ∈ s, coin.two.prob (fail g) ≤ 2*loss*raw.pins.weight s := by
    intro g hg
    let bad := fun t => ¬rule.ok g t
    let orig := fun x : Table Bit × Table Bit => bad x.1 ∧ s ⊆ raw.pins.success x.1
    let later := fun x : Table Bit × Table Bit => bad (raw.after place site x) ∧ s ⊆ raw.pins.success x.1
    have h₁ : coin.two.prob orig ≤ loss * raw.pins.weight s := by
      rw [show coin.two.prob orig = raw.pins.joint bad s from coin.law.tensor_first _ (fun y => bad y ∧ s ⊆ raw.pins.success y)]
      exact (div_le_iff₀ (raw.pins.positive s)).mp (hr.screen g s hk (hc g hg))
    have h₂ : coin.two.prob later ≤ loss * raw.pins.weight s := by
      unfold later
      rw [raw.joint_after]
      apply mul_le_mul_of_nonneg_right _ (raw.pins.positive s).le
      exact hr.screen g _ ((Finset.card_filter_le ..).trans hk) ((hc g hg).sub (Finset.filter_subset ..))
    apply le_trans _ ((coin.two.either orig later).trans (show _ ≤ 2*loss*raw.pins.weight s by linarith))
    exact coin.two.mono fun _ ⟨hp,h⟩ => h.imp (fun h => ⟨h,hp⟩) (fun h => ⟨h,hp⟩)
  calc
    _ ≤ ∑ g ∈ s, coin.two.prob (fail g) := coin.two.union_finset ..
    _ ≤ ∑ _ ∈ s, 2*loss*raw.pins.weight s := Finset.sum_le_sum each
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      have hn := hr.nonneg
      have hp := raw.pins.positive s
      linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : (s.card : ℝ) ≤ K)
        (show 0 ≤ 2*loss*raw.pins.weight s by positivity)]

include hr hk hc in
theorem Reliable.joint (site : Z) (hg : gamma ≤ margin^K - 2*K*loss) :
    gamma * raw.pins.weight s ≤ coin.two.prob (fun x => s ⊆ rule.pass x.1 ∧
      ∀ g ∈ s, place g ≠ site → g ∈ rule.pass (raw.after place site x)) := by
  let start := fun x => s ⊆ raw.pins.success x ∧ ∀ g ∈ s, All (rule.barriers g) x
  let stop := fun x : Table Bit × Table Bit => s ⊆ rule.pass x.1 ∧
    ∀ g ∈ s, place g ≠ site → g ∈ rule.pass (raw.after place site x)
  let fail := fun x : Table Bit × Table Bit => ∃ g ∈ s, s ⊆ raw.pins.success x.1 ∧
    (¬rule.ok g x.1 ∨ ¬rule.ok g (raw.after place site x))
  have cover : ∀ x, start x.1 → stop x ∨ fail x := by
    intro x hx
    by_cases hn : fail x
    · exact .inr hn
    have pass : ∀ g ∈ s, rule.ok g x.1 ∧ rule.ok g (raw.after place site x) := by
      intro g h
      exact ⟨by_contra (fun hh => hn ⟨g,h,hx.1,.inl hh⟩),by_contra (fun hh => hn ⟨g,h,hx.1,.inr hh⟩)⟩
    left
    exact ⟨fun g h => (rule.mem ..).mpr ⟨hx.1 h,hx.2 g h,(pass g h).1⟩,fun g h he =>
      (rule.mem ..).mpr ⟨(raw.fixed place site x he).mp (hx.1 h),
        rule.barriers_keep site x g (hx.2 g h),(pass g h).2⟩⟩
  have low : margin^K * raw.pins.weight s ≤ coin.two.prob (fun x => start x.1) :=
    (hr.start hk).trans_eq (coin.law.tensor_first _ start).symm
  have high : coin.two.prob fail ≤ 2*K*loss*raw.pins.weight s := hr.failures hk hc site
  apply le_trans _ (coin.two.event_loss _ _ _ cover)
  linarith [mul_le_mul_of_nonneg_right hg (raw.pins.positive s).le]

include hr hk hc in
theorem Reliable.passage [Nonempty Z] (hg : gamma ≤ margin^K - 2*K*loss) :
    gamma * raw.pins.weight s ≤ coin.law.prob (fun x => s ⊆ rule.pass x) := by
  rw [← coin.law.tensor_first coin.law (fun x => s ⊆ rule.pass x)]
  exact (hr.joint hk hc (Classical.arbitrary Z) hg).trans (coin.two.mono (fun _ h => h.1))

theorem compatible_of_possible (hs : ∃ x, s ⊆ rule.pass x) : ∀ g ∈ s, rule.Compatible place s g := by
  obtain ⟨x,hx⟩ := hs
  exact fun g hg => .inr ⟨x,hx.trans (Finset.filter_subset ..),((rule.mem ..).mp (hx hg)).2.2⟩

variable [Nonempty Z] (hg : gamma ≤ margin^K - 2*K*loss) (thr : Thresholds K)
  (bad : I → Table Bit → Prop) (screened : ∀ g x, rule.ok g x → raw.pins.Screen thr (bad g) x)

def Reliable.gates : Trial.Gates raw.pins place K gamma (thr.value K) where
  pass := rule.pass
  pinned _ := Finset.filter_subset ..
  bad := bad
  screen x g hh := (screened g x ((rule.mem ..).mp hh).2.2).1
  possible _ hk hs := hr.passage hk (compatible_of_possible hs) hg
  compatible x g hh s hs hk := ((screened g x ((rule.mem ..).mp hh).2.2).2 s
    (hs.trans (Finset.filter_subset ..)) hk).trans (thr.mono hk)

theorem Reliable.resample (site : Z) : Nonempty ((hr.gates hg thr bad screened).Resample site) := by
  refine ⟨{
    Resp := Table Bit × Table Bit, law := coin.two, before := Prod.fst, after := raw.after place site,
    marginal := coin.marginal _, fixed := fun x g => raw.fixed place site x,
    extra := raw.extra place site, possible := fun s hk hs => hr.joint hk (compatible_of_possible hs) site hg }⟩

end OAI.Geometry.Hirsch.Layer.Coins.Rules
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Screening
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Coins

open Table

variable {Bit I Z : Type} [Fintype Bit] [DecidableEq Bit] [Fintype I]
  {coin : Coins Bit} {raw : coin.Raw I} {place : I → Z}
  {K : ℕ} {margin loss : ℝ}

namespace Rules

def initial (raw : coin.Raw I) : Rules raw where
  barriers _ := ∅
  separate _ _ := Finset.disjoint_empty_left _
  ok _ _ := True

theorem initial_reliable (raw : coin.Raw I) (place : I → Z) (K : ℕ) :
    (initial raw).Reliable place K 1 0 := by
  refine ⟨one_pos,le_rfl,le_rfl,fun _ => by simp [initial,weight],?_⟩
  intro g s _ _
  simp [initial,Pins.given,Pins.joint,Law.prob]

variable (rule : Rules raw) (thr : Thresholds K) (bad : I → Table Bit → Prop)

def screen : Rules raw :=
  { rule with ok := fun g x => rule.ok g x ∧ raw.pins.Screen thr (bad g) x }

theorem screen_pass (x : Table Bit) : (rule.screen thr bad).pass x ⊆ rule.pass x := by
  intro g hg
  obtain ⟨hp,hb,hs,_⟩ := (mem ..).mp hg
  exact (mem ..).mpr ⟨hp,hb,hs⟩

theorem reliable_screen (hr : rule.Reliable place K margin loss)
    (ignore : ∀ g s, s.card ≤ K → (∀ i ∈ s, place i = place g) → raw.pins.given (bad g) s ≤ thr.value 0) :
    (rule.screen thr bad).Reliable place K margin (loss + (1+4^K)*thr.value K) := by
  refine ⟨hr.pos,hr.small,?_,hr.barriers,fun g s hk hc => ?_⟩
  · have := thr.positive K
    exact add_nonneg hr.nonneg (by positivity)
  · have old : rule.Compatible place s g := hc.imp_right (fun ⟨x,hx,h,_⟩ => ⟨x,hx,h⟩)
    have compatible : raw.pins.Compatible thr (bad g) s := by
      rcases hc with hh | ⟨x,hx,_,hs⟩
      · exact fun t ht hk => (ignore g t hk (fun i hi => hh i (ht hi))).trans (thr.mono (by omega))
      · exact raw.pins.passes thr _ hs hx
    have h₁ := hr.screen g s hk old
    have h₂ := raw.pins.screen_cost thr (bad g) hk compatible
    rw [← Pins.cond_prob] at h₁ h₂ ⊢
    exact ((raw.pins.cond s).mono (fun _ h => not_and_or.mp h)).trans
      (((raw.pins.cond s).either _ _).trans (add_le_add h₁ h₂))

end Rules

namespace Raw

variable (raw fresh : coin.Raw I)

def Separate := ∀ i j, Disjoint (raw.bits i) (fresh.bits j)

def join (hd : raw.Separate fresh) : coin.Raw I where
  bits i := raw.bits i ∪ fresh.bits i
  rate := raw.rate * fresh.rate
  pos := mul_pos raw.pos fresh.pos
  weight i := by unfold Coins.weight; rw [Finset.prod_union (hd i i)]; exact congrArg₂ (· * ·) (raw.weight i) (fresh.weight i)
  unique i j h := by
    rw [Finset.disjoint_union_left,Finset.disjoint_union_right,Finset.disjoint_union_right]
    exact ⟨⟨raw.unique i j h,hd i j⟩,⟨(hd j i).symm,fresh.unique i j h⟩⟩

theorem join_success (hd : raw.Separate fresh) (x : Table Bit) :
    (raw.join fresh hd).pins.success x = raw.pins.success x ∩ fresh.pins.success x := by
  ext i
  simp only [Finset.mem_inter,mem,join,All,Finset.mem_union]
  aesop

theorem join_given (hd : raw.Separate fresh) (e : Table Bit → Prop)
    (he : Reads (↑(fresh.bitsOf Finset.univ))ᶜ e) (s : Finset I) :
    (raw.join fresh hd).pins.given e s = raw.pins.given e s := by
  let A : Set Bit := ↑(fresh.bitsOf Finset.univ)
  have hp : Reads Aᶜ (fun x => s ⊆ raw.pins.success x) := by
    apply (raw.reads s).mono
    intro b hb hh
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hh
    exact Finset.disjoint_left.mp (hd i j) hi hj
  have hq : Reads A (fun x => s ⊆ fresh.pins.success x) := by
    apply (fresh.reads s).mono
    intro b hb
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hb
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
  have hi := coin.independent (e := fun x => e x ∧ s ⊆ raw.pins.success x)
    (fun x y h => congrArg₂ And (he x y h) (hp x y h)) hq
  unfold Pins.given Pins.joint
  simp only [join_success,Finset.subset_inter_iff,← and_assoc]
  rw [hi,fresh.pins.prob]
  change _ * fresh.rate^s.card / (raw.rate * fresh.rate)^s.card = _
  rw [mul_pow,mul_div_mul_right _ _ (pow_ne_zero _ fresh.pos.ne')]; rfl

end Raw

namespace Rules

variable {fresh : coin.Raw I} (rule : Rules raw) (hd : raw.Separate fresh)
  (bars : I → Finset Bit) (sep : ∀ i j, Disjoint (rule.barriers i ∪ bars i) ((raw.join fresh hd).bits j))

def next : Rules (raw.join fresh hd) where
  barriers i := rule.barriers i ∪ bars i
  separate := sep
  ok := rule.ok

theorem next_pass (x : Table Bit) (g : I) :
    g ∈ (rule.next hd bars sep).pass x ↔
      g ∈ rule.pass x ∧ g ∈ fresh.pins.success x ∧ All (bars g) x := by
  rw [mem,Raw.join_success,mem,Finset.mem_inter]
  simp only [next,All,Finset.mem_union]
  aesop

theorem reliable_next (hr : rule.Reliable place K margin loss)
    (hdep : ∀ g, Reads (↑(fresh.bitsOf Finset.univ))ᶜ (rule.ok g))
    {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1) (hb : ∀ g, v ≤ coin.weight (bars g)) :
    (rule.next hd bars sep).Reliable place K (margin*v) loss := by
  refine ⟨mul_pos hr.pos hv,(mul_le_of_le_one_left hv.le hr.small).trans hv',hr.nonneg,fun i => ?_,fun g s hk hc => ?_⟩
  · exact (mul_le_mul (hr.barriers i) (hb i) hv.le (coin.weight_pos _).le).trans (coin.weight_union ..)
  · have old : rule.Compatible place s g := by
      rcases hc with hc | ⟨x,hx,hh⟩
      · exact .inl hc
      · rw [Raw.join_success] at hx
        exact .inr ⟨x,hx.trans Finset.inter_subset_left,hh⟩
    change (raw.join fresh hd).pins.given (fun x => ¬rule.ok g x) s ≤ loss
    rw [raw.join_given fresh hd _ (fun x y h => congrArg Not (hdep g x y h))]
    exact hr.screen g s hk old

end Rules
end OAI.Geometry.Hirsch.Layer.Coins
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_LocalBits
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Coins.Raw

open Table

variable {Bit I : Type} [Fintype Bit] [DecidableEq Bit] [Fintype I]
  {coin : Coins Bit} (raw : coin.Raw I)

def force (s : Finset I) (x : Table Bit) := Table.replace (↑(raw.bitsOf s)) x (fun _ => true)

theorem forced (s : Finset I) (e : Table Bit → Prop) :
    coin.law.prob (fun x => e (raw.force s x)) = raw.pins.given e s := by
  let A : Set Bit := ↑(raw.bitsOf s)
  have fixed : ∀ x, s ⊆ raw.pins.success x → raw.force s x = x := by
    intro x hx
    have hh := (raw.all s x).mp hx
    funext b
    by_cases hb : b ∈ raw.bitsOf s
    · simp [force,Table.replace,hb,hh b hb]
    · simp [force,Table.replace,hb]
  have free : Reads Aᶜ (fun x => e (raw.force s x)) := by
    intro x y hh
    apply congrArg e
    funext b
    by_cases hb : b ∈ raw.bitsOf s
    · simp [force,Table.replace,hb]
    · simp [force,Table.replace,hb,hh (show b ∈ Aᶜ from hb)]
  have hi := coin.independent free (raw.reads s)
  apply (eq_div_iff (raw.pins.positive s).ne').mpr
  change _ * raw.pins.rate^s.card = _
  rw [← raw.pins.prob,← hi]
  apply coin.law.eq_prob
  intro x
  by_cases hh : s ⊆ raw.pins.success x
  · simp only [fixed _ hh]
  · simp [hh]

theorem given_restrict {e : Table Bit → Prop} {A : Set Bit} (he : Reads A e) (keys : Finset I)
    (hk : ∀ j ∉ keys, ∀ b ∈ raw.bits j, b ∉ A) (s : Finset I) :
    raw.pins.given e s = raw.pins.given e (s ∩ keys) := by
  rw [← forced,← forced]
  apply coin.law.eq_prob
  intro x
  apply iff_of_eq
  apply he
  intro b hb
  have same : b ∈ raw.bitsOf s ↔ b ∈ raw.bitsOf (s ∩ keys) := by
    simp only [bitsOf,Finset.mem_biUnion,Finset.mem_inter]
    exact ⟨fun ⟨j,hj,hm⟩ => ⟨j,⟨hj,by_contra (fun hn => hk j hn b hm hb)⟩,hm⟩,
      fun ⟨j,hj,hm⟩ => ⟨j,hj.1,hm⟩⟩
  simp only [force,Table.replace,Finset.mem_coe,same]

theorem screen_restrict {e : Table Bit → Prop} {A : Set Bit} (he : Reads A e) (keys : Finset I)
    (hk : ∀ j ∉ keys, ∀ b ∈ raw.bits j, b ∉ A) {K : ℕ} (thr : Thresholds K) (x : Table Bit) :
    raw.pins.Screen thr e x ↔ ¬e x ∧ raw.pins.Compatible thr e (raw.pins.success x ∩ keys) := by
  refine ⟨fun h => ⟨h.1,raw.pins.passes thr e h Finset.inter_subset_left⟩,fun ⟨hn,hc⟩ => ⟨hn,?_⟩⟩
  intro s hs hm
  have hh := Finset.card_le_card (Finset.inter_subset_left : s ∩ keys ⊆ s)
  rw [raw.given_restrict he keys hk]
  exact (hc _ (Finset.inter_subset_inter hs Finset.Subset.rfl) (hh.trans hm)).trans (thr.mono hh)

theorem reads_screen {e : Table Bit → Prop} {A : Set Bit} (he : Reads A e)
    (whole : ∀ j b, b ∈ raw.bits j → b ∈ A → ↑(raw.bits j) ⊆ A) {K : ℕ} (thr : Thresholds K) :
    Reads A (raw.pins.Screen thr e) := by
  let keys := Finset.univ.filter (fun j => ↑(raw.bits j) ⊆ A)
  have hk : ∀ j ∉ keys, ∀ b ∈ raw.bits j, b ∉ A := by
    intro j hj b hb hm
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,whole j b hb hm⟩)
  intro x y hh
  have same : raw.pins.success x ∩ keys = raw.pins.success y ∩ keys := by
    ext j
    by_cases hj : j ∈ keys
    · have hv := ((reads_all (raw.bits j)).mono (Finset.mem_filter.mp hj).2) x y hh
      simp only [Finset.mem_inter,hj,and_true,mem,hv]
    · simp [hj]
  apply propext
  rw [raw.screen_restrict he keys hk,raw.screen_restrict he keys hk,same,he x y hh]

end OAI.Geometry.Hirsch.Layer.Coins.Raw
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Board
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer

abbrev Board (I : Type) (n : ℕ) := World I (n*3)

namespace Board

variable {I : Type} {n : ℕ} (w : Board I n)

def place (i : I) := w.layer i / 3
def Middle (i : I) := w.layer i % 3 = 1
def Shore (d : Bool) (i : I) := w.layer i % 3 = if d then 2 else 0

def loc (d : Bool) (i : I) := if d then w.layer i else n*3-1-w.layer i

def num (d : Bool) (i : I) := w.loc d i / 3

theorem num_lt (d : Bool) (i : I) : w.num d i < n := by
  have := w.bound i
  unfold num loc
  split <;> omega

theorem same (d : Bool) (i j : I) : w.num d i = w.num d j ↔ w.place i = w.place j := by
  have := w.bound i
  have := w.bound j
  cases d <;> simp [num,loc,place]; omega

theorem reverse (d : Bool) (i : I) : w.num (!d) i + w.num d i + 1 = n := by
  have := w.bound i
  cases d <;> simp [num,loc] <;> omega

theorem loc_step (d : Bool) {i : I} (hi : w.live i) : w.loc d (w.step i d) = w.loc d i + 1 := by
  have := w.bound i
  have := w.east i hi
  have := w.west i hi
  cases d <;> simp [loc] <;> omega

theorem shore_loc (d : Bool) (i : I) : w.Shore d i ↔ w.loc d i % 3 = 2 := by
  have := w.bound i
  cases d <;> simp [Shore,loc]; omega

theorem middle_loc (d : Bool) (i : I) : w.Middle i ↔ w.loc d i % 3 = 1 := by
  have := w.bound i
  cases d <;> simp [Middle,loc]; omega

theorem middle_step {i : I} (hm : w.Middle i) (hl : w.live i) (d : Bool) :
    w.Shore d (w.step i d) ∧ w.place (w.step i d) = w.place i := by
  have := w.loc_step d hl
  have := (w.middle_loc d i).mp hm
  rw [w.shore_loc,← w.same d]
  unfold num
  omega

structure Round where
  mark : I → Bool → Prop
  middle : ∀ i d, mark i d → w.Middle i ∧ w.live i
  jump : I → Bool → I → Prop
  localJump : ∀ i d j, jump i d j → w.live i ∧ w.layer j = w.layer i ∧ w.rank j < w.rank i

abbrev Budget := ℕ → ℕ

def flat (d : ℕ) : Budget := fun _ => d

def atLayer (j : ℕ) : Budget := fun k => if k = j then 1 else 0

def ahead (d : Bool) (i : I) : Budget :=
  fun j => if (if d then w.layer i ≤ j else j ≤ w.layer i) then 1 else 0

theorem ahead_one (d : Bool) (i : I) : w.ahead d i ≤ flat 1 := by intro j; simp only [ahead,flat]; split_ifs <;> omega

theorem ahead_step (d : Bool) {i : I} (hi : w.live i) :
    atLayer (w.layer i) + w.ahead d (w.step i d) = w.ahead d i := by
  have := w.east i hi
  have := w.west i hi
  ext j
  cases d <;> simp only [atLayer,ahead,Pi.add_apply,Bool.false_eq_true,↓reduceIte] <;> split_ifs <;> omega

namespace Round

variable {w} (r : w.Round)

def charge (i : I) (d : Bool) : List I := if r.mark i d then [w.step i d] else []

theorem charge_mem {i j : I} {d : Bool} : j ∈ r.charge i d ↔ r.mark i d ∧ j = w.step i d := by
  by_cases h : r.mark i d <;> simp [charge,h]

def Move (i : I) (d : Bool) (j : I) := w.live i ∧ (j = w.step i d ∨ r.jump i d j)

theorem basic {i : I} (hi : w.live i) (d : Bool) : r.Move i d (w.step i d) := ⟨hi,.inl rfl⟩

theorem falls {i j : I} {d : Bool} (hm : r.Move i d j) : w.rank j < w.rank i := by
  rcases hm with ⟨hl,rfl | hh⟩
  · exact w.decrease _ hl _
  · exact (r.localJump _ _ _ hh).2.2

inductive Trip (area : Set ℕ) : I → I → Budget → List I → Prop
  | nil {i b} : Trip area i i b []
  | go {i j k d b a path} (inside : w.place i ∈ area) (move : r.Move i d j)
      (allow : atLayer (w.layer i) + a ≤ b) (tail : Trip area j k a path) :
      Trip area i k b (r.charge i d ++ path)

def Ends (w : Board I n) (area : Set ℕ) (d : Bool) (i : I) :=
  (w.place i ∈ area ∧ ¬w.live i) ∨ (w.place i ∉ area ∧ w.Shore (!d) i)

def test (area : Set ℕ) (d : Bool) (b : Budget) (i : I) : Trial I :=
  {path | ∃ j, Ends w area d j ∧ r.Trip area i j b path}

def paths (area : Set ℕ) (b : Budget) (i : I) : Trial I :=
  {path | ∃ j, r.Trip area i j b path}

variable {r} {area : Set ℕ} {i j k : I} {a b c : Budget} {path path' : List I}

theorem Trip.more (h : r.Trip area i j a path) (hb : a ≤ b) : r.Trip area i j b path := by
  cases h with
  | nil => exact .nil
  | go hi hm ha ht => exact .go hi hm (ha.trans hb) ht

theorem Trip.append (h : r.Trip area i j a path) (h' : r.Trip area j k b path') :
    r.Trip area i k (a+b) (path ++ path') := by
  induction h with
  | nil => exact h'.more (fun _ => Nat.le_add_left ..)
  | go hi hm ha ht ih =>
    rw [List.append_assoc]
    exact .go hi hm (by rw [← add_assoc]; exact add_le_add_left ha _) (ih h')

theorem Trip.widen (h : r.Trip area i j a path) {s : Set ℕ} (hs : area ⊆ s) : r.Trip s i j a path := by
  induction h with
  | nil => exact .nil
  | go hi hm ha ht ih => exact .go (hs hi) hm ha ih

theorem Trip.member (h : r.Trip area i j a path) {g : I} (hg : g ∈ path) :
    w.place g ∈ area ∧ w.rank g < w.rank i := by
  induction h with
  | nil => simp at hg
  | go hi hm ha ht ih =>
    rcases List.mem_append.mp hg with hh | hh
    · obtain ⟨hc,rfl⟩ := r.charge_mem.mp hh
      exact ⟨(w.middle_step (r.middle _ _ hc).1 hm.1 _).2.symm ▸ hi,w.decrease _ hm.1 _⟩
    · exact ⟨(ih hh).1,(ih hh).2.trans (r.falls hm)⟩

theorem test_mono (r : w.Round) (area : Set ℕ) (d : Bool) (i : I) (h : a ≤ b) :
    (r.test area d a i).Refines (r.test area d b i) := by
  rintro s hs path ⟨j,hj,hp⟩
  exact hs path ⟨j,hj,hp.more h⟩

end Round
end Board
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Redirect
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board.Round

variable {I : Type} {n : ℕ} {w : Board I n}
  {r q : w.Round} {area : Set ℕ} {i j k g : I} {a b c : Budget} {path pre rest : List I}

theorem Trip.split (h : r.Trip area i j b path) (he : path = pre ++ g :: rest) :
    ∃ u d a, r.Trip area i u a pre ∧ w.place u ∈ area ∧ r.mark u d ∧
      w.step u d = g ∧ a + atLayer (w.layer u) ≤ b := by
  induction h generalizing pre with
  | nil => simp at he
  | @go i j k d b a path hi hm ha ht ih =>
    have more : ∀ l, path = l ++ g :: rest → pre = r.charge i d ++ l →
        ∃ u e f, r.Trip area i u f pre ∧ w.place u ∈ area ∧ r.mark u e ∧
          w.step u e = g ∧ f + atLayer (w.layer u) ≤ b := by
      intro l he' he''
      obtain ⟨u,e,f,hf,hu,hg,hkey,hb⟩ := ih he'
      rw [he'']
      exact ⟨u,e,_,.go hi hm le_rfl hf,hu,hg,hkey,by
        rw [add_assoc]; exact (add_le_add_right hb _).trans ha⟩
    by_cases hc : r.mark i d
    swap
    · exact more pre (by simpa [charge,hc] using he) (by simp [charge,hc])
    cases pre with
    | nil =>
      have hg : w.step i d = g := (List.cons.inj (by simpa only [charge,ite_eq_left hc,
        List.singleton_append,List.nil_append] using he)).1
      exact ⟨i,d,0,.nil,hi,hc,hg,by simpa using (le_self_add.trans ha)⟩
    | cons x l =>
      simp only [charge,ite_eq_left hc,List.cons_append,List.nil_append,List.cons.injEq] at he
      exact more l he.2 (by simp [charge,hc,he.1])

theorem Trip.step (hi : w.place i ∈ area) {d : Bool} (hm : r.Move i d j) :
    r.Trip area i j (atLayer (w.layer i)) (r.charge i d) := by
  simpa using Trip.go hi hm (le_refl (atLayer (w.layer i) + 0)) (.nil (b := 0))

theorem Trip.redirect (h : r.Trip area i j b (pre ++ g :: rest)) :
    r.Trip area i g b (pre ++ [g]) := by
  obtain ⟨u,d,a,hp,hu,hc,rfl,hb⟩ := h.split rfl
  simpa [charge,hc] using (hp.append (.step hu (r.basic (r.middle _ _ hc).2 d))).more hb

theorem Trip.carry {d : Bool} {s : Finset I} (h : r.Trip area i j a path)
    (hn : ¬Trial.Hit s path) (hc : (r.test area d c i).Covers s) (hb : a+b ≤ c) :
    (r.test area d b j).Covers s := by
  rintro l ⟨v,hv,ht⟩
  obtain ⟨g,hg,hs⟩ := hc _ ⟨v,hv,(h.append ht).more hb⟩
  exact ⟨g,(List.mem_append.mp hg).resolve_left (fun hh => hn ⟨g,hh,hs⟩),hs⟩

theorem transfers (d : Bool) (hb : a+b ≤ c) :
    (r.paths area a i).Transfers (r.test area d c i) (r.test area d b) := by
  rintro pre g rest ⟨j,hp⟩ s hc hn hg
  apply hp.redirect.carry _ hc hb
  rintro ⟨v,hv,hs⟩
  rcases List.mem_append.mp hv with hh | hh
  · exact hn ⟨v,hh,hs⟩
  · exact hg (List.mem_singleton.mp hh ▸ hs)

theorem Trip.bound (h : r.Trip area i j b path) (x : ℕ) :
    (Trial.keysAt w.place path {x}).card ≤ b (3*x+1) := by
  induction h with
  | nil => simp [Trial.keysAt]
  | @go i j k d b a path hi hm ha ht ih =>
    have hh := ha (3*x+1)
    simp only [Pi.add_apply] at hh
    by_cases hc : r.mark i d
    swap
    · simpa [charge,hc] using ih.trans (Nat.le_add_left .. |>.trans hh)
    have mid := (r.middle _ _ hc).1
    have eq := (w.middle_step mid hm.1 d).2
    by_cases hx : w.place i = x
    · have he : 3*x+1 = w.layer i := by unfold Middle at mid; unfold place at hx; omega
      simp only [atLayer,ite_eq_left he] at hh
      have sub : Trial.keysAt w.place (r.charge i d ++ path) {x} ⊆
          insert (w.step i d) (Trial.keysAt w.place path {x}) := by
        intro v hv; simp [charge,hc] at hv ⊢; tauto
      have := (Finset.card_le_card sub).trans (Finset.card_insert_le ..)
      omega
    · have he : Trial.keysAt w.place (r.charge i d ++ path) {x} =
          Trial.keysAt w.place path {x} := by
        ext v; simp [charge,hc]; grind
      rw [he]; omega

def tests (r : w.Round) (area : Set ℕ) (dir : Bool) (i : I) (a b : Budget) (e d : ℕ)
    (he : a ≤ flat e) (hb : a + flat d ≤ b) : Trial.Tests w.place e d where
  short := r.test area dir a i
  long := r.test area dir b i
  next := r.test area dir (flat d)
  refines := test_mono _ _ _ _ (le_self_add.trans hb)
  transfer := fun pre g rest ⟨j,_,ht⟩ => transfers dir hb pre g rest ⟨j,ht⟩
  shortBound := fun _ ⟨_,_,ht⟩ x => (ht.bound x).trans (he _)
  nextBound := fun _ _ ⟨_,_,ht⟩ x => ht.bound x

structure Finer (q r : w.Round) : Prop where
  marks : ∀ i d, q.mark i d → r.mark i d
  jumps : ∀ i d j, r.jump i d j → q.jump i d j

theorem Finer.refl (r : w.Round) : r.Finer r := ⟨fun _ _ h => h,fun _ _ _ h => h⟩

theorem Finer.trip (h : q.Finer r) (ht : r.Trip area i j b path) :
    ∃ l, q.Trip area i j b l ∧ l ⊆ path := by
  induction ht with
  | nil => exact ⟨[],.nil,fun _ hh => hh⟩
  | go hi hm ha ht ih =>
    obtain ⟨l,hl,hs⟩ := ih
    refine ⟨_,.go hi ⟨hm.1,hm.2.imp_right (h.jumps _ _ _)⟩ ha hl,?_⟩
    intro v hv
    rcases List.mem_append.mp hv with hh | hh
    · obtain ⟨hc,he⟩ := q.charge_mem.mp hh
      exact List.mem_append_left _ (r.charge_mem.mpr ⟨h.marks _ _ hc,he⟩)
    · exact List.mem_append_right _ (hs hh)

theorem Finer.test (h : q.Finer r) {d : Bool} (hb : a ≤ b) :
    (r.test area d a i).Refines (q.test area d b i) := by
  rintro s hc path ⟨j,hj,ht⟩
  obtain ⟨l,hl,hs⟩ := h.trip ht
  obtain ⟨g,hg,hm⟩ := hc _ ⟨j,hj,hl.more hb⟩
  exact ⟨g,hs hg,hm⟩

end OAI.Geometry.Hirsch.Layer.Board.Round
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Rays
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board

variable {I : Type} {n : ℕ} (w : Board I n)

theorem shore_inj {d e : Bool} {i : I} (h : w.Shore d i) (h' : w.Shore e i) : d = e := by
  cases d <;> cases e <;> simp_all [Shore]

theorem shore_cross {i : I} {d : Bool} (hi : w.live i) (h : w.place (w.step i d) ≠ w.place i) :
    w.Shore (!d) (w.step i d) := by
  have := w.east i hi
  have := w.west i hi
  cases d <;> simp [place,Shore] at * <;> omega

inductive Ray (area : Set ℕ) (d : Bool) : I → I → Prop
  | self {i} : Ray area d i i
  | go {i j} (hi : w.place i ∈ area) (hl : w.live i) (rest : Ray area d (w.step i d) j) :
      Ray area d i j

variable {w} {area : Set ℕ} {d : Bool} {i j k g : I}

theorem Ray.join (h : w.Ray area d i j) (h' : w.Ray area d j k) : w.Ray area d i k := by
  induction h with
  | self => exact h'
  | go hi hl ht ih => exact .go hi hl (ih h')

theorem Ray.forward (h : w.Ray area d i j) : w.loc d i ≤ w.loc d j := by
  induction h with
  | self => rfl
  | go hi hl ht ih => rw [w.loc_step d hl] at ih; omega

theorem Ray.ordered (h : w.Ray area d i j) (h' : w.Ray area d i k)
    (hle : w.loc d j ≤ w.loc d k) : w.Ray area d j k := by
  induction h with
  | self => exact h'
  | go hi hl ht ih =>
    cases h' with
    | self => have := ht.forward; rw [w.loc_step d hl] at this; omega
    | go _ _ ht' => exact ih ht' hle

theorem Ray.eq_of_loc (h : w.Ray area d i j) (he : w.loc d i = w.loc d j) : i = j := by
  cases h with
  | self => rfl
  | go hi hl ht => have := ht.forward; rw [w.loc_step d hl] at this; omega

theorem Ray.reach (w : Board I n) (area : Set ℕ) (d : Bool) : ∀ i, w.place i ∈ area →
    ∃ j, w.Ray area d i j ∧ Round.Ends w area d j := by
  apply w.induct
  intro i ih hi
  by_cases hl : w.live i
  swap
  · exact ⟨i,.self,.inl ⟨hi,hl⟩⟩
  by_cases hj : w.place (w.step i d) ∈ area
  · obtain ⟨j,ht,he⟩ := ih hl d hj
    exact ⟨j,.go hi hl ht,he⟩
  · exact ⟨_,.go hi hl .self,.inr ⟨hj,w.shore_cross hl (fun he => hj (he.symm ▸ hi))⟩⟩

namespace Round

variable (r : w.Round)

def On (area : Set ℕ) (d : Bool) (i g : I) :=
  ∃ u, w.Ray area d i u ∧ w.place u ∈ area ∧ r.mark u d ∧ w.step u d = g

variable {r}

theorem On.info (h : r.On area d i g) : w.Shore d g ∧ w.place g ∈ area ∧
    w.Ray area d i g ∧ w.loc d i < w.loc d g := by
  obtain ⟨u,hr,hu,hm,rfl⟩ := h
  obtain ⟨hm,hl⟩ := r.middle _ _ hm
  obtain ⟨hg,he⟩ := w.middle_step hm hl d
  exact ⟨hg,he.symm ▸ hu,hr.join (.go hu hl .self),by rw [w.loc_step d hl]; exact Nat.lt_succ_of_le hr.forward⟩

theorem On.strict (h : r.On area d i g) (hi : w.Shore d i) : w.num d i < w.num d g := by
  have := h.info.2.2.2
  have := (w.shore_loc d i).mp hi
  unfold num; omega

theorem On.extend (h : r.On area d j g) (hr : w.Ray area d i j) : r.On area d i g := by
  obtain ⟨u,h,hu,hm,he⟩ := h
  exact ⟨u,hr.join h,hu,hm,he⟩

theorem On.later (h : r.On area d i g) (hr : w.Ray area d i j) (hj : w.num d j < w.num d g) :
    r.On area d j g := by
  obtain ⟨u,h,hu,hm,rfl⟩ := h
  refine ⟨u,hr.ordered h ?_,hu,hm,rfl⟩
  have := w.loc_step d (r.middle _ _ hm).2
  unfold num at hj; omega

theorem On.unique (h : r.On area d i j) (h' : r.On area d i k) (he : w.place j = w.place k) : j = k := by
  have he' := (w.same d j k).mpr he
  have := (w.shore_loc d j).mp h.info.1
  have := (w.shore_loc d k).mp h'.info.1
  have hh : w.loc d j = w.loc d k := by unfold num at he'; omega
  exact (h.info.2.2.1.ordered h'.info.2.2.1 hh.le).eq_of_loc hh

theorem Finer.on {q : w.Round} (h : q.Finer r) (hg : q.On area d i g) : r.On area d i g := by
  obtain ⟨u,hr,hu,hm,he⟩ := hg
  exact ⟨u,hr,hu,h.marks _ _ hm,he⟩

theorem trace (r : w.Round) (h : w.Ray area d i j) :
    ∃ path b, r.Trip area i j b path ∧ b + w.ahead d j = w.ahead d i ∧
      ∀ g ∈ path, r.On area d i g ∧ w.loc d g ≤ w.loc d j := by
  induction h with
  | self => exact ⟨[],0,.nil,zero_add _,by simp⟩
  | go hi hl ht ih =>
    obtain ⟨l,b,hb,he,hg⟩ := ih
    refine ⟨_,_,.go hi (r.basic hl d) le_rfl hb,by rw [add_assoc,he,w.ahead_step d hl],?_⟩
    intro g hm
    rcases List.mem_append.mp hm with hh | hh
    · obtain ⟨hc,rfl⟩ := r.charge_mem.mp hh
      exact ⟨⟨_,.self,hi,hc,rfl⟩,ht.forward⟩
    · exact ⟨(hg _ hh).1.extend (.go hi hl .self),(hg _ hh).2⟩

theorem spine (r : w.Round) (hi : w.place i ∈ area) (d : Bool) :
    ∃ l ∈ r.test area d (flat 1) i, ∀ g ∈ l, r.On area d i g := by
  obtain ⟨j,hj,he⟩ := Ray.reach w area d i hi
  obtain ⟨l,b,ht,hb,hg⟩ := r.trace hj
  exact ⟨l,⟨j,he,ht.more (le_self_add.trans (hb.le.trans (w.ahead_one d i)))⟩,fun g h => (hg g h).1⟩

theorem hits {s : Finset I} {b : Budget} (hi : w.place i ∈ area) (hb : flat 1 ≤ b)
    (hc : (r.test area d b i).Covers s) : ∃ g ∈ s, r.On area d i g := by
  obtain ⟨l,hl,hh⟩ := r.spine hi d
  obtain ⟨g,hg,hm⟩ := test_mono _ _ _ _ hb _ hc _ hl
  exact ⟨g,hm,hh _ hg⟩

theorem On.first {s t : Finset I} {b : Budget} (h : r.On area d i g) (hg : g ∈ t)
    (hb : flat 1 ≤ b) (hs : (r.paths area b i).Before s t) :
    ∃ j ∈ s, r.On area d i j ∧ w.num d j < w.num d g := by
  obtain ⟨u,hr,hu,hm,rfl⟩ := h
  obtain ⟨l,a,ht,he,hh⟩ := r.trace hr
  have hl := (r.middle _ _ hm).2
  have hf : a + atLayer (w.layer u) ≤ b := by
    rw [← w.ahead_step d hl,← add_assoc] at he
    exact le_self_add.trans (he.le.trans ((w.ahead_one d i).trans hb))
  have path := (ht.append (.step hu (r.basic hl d))).more hf
  simp only [charge,ite_eq_left hm] at path
  obtain ⟨j,hj,hjs⟩ := hs l _ [] ⟨_,path⟩ hg
  obtain ⟨ho,hj'⟩ := hh _ hj
  refine ⟨j,hjs,ho,?_⟩
  have := (w.shore_loc d j).mp ho.info.1
  have := w.loc_step d hl
  unfold num; omega

end Round
end OAI.Geometry.Hirsch.Layer.Board
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Endpoints
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board

variable {I : Type} {n : ℕ} (w : Board I n) (d : Bool) (s : Finset I)

def left := sInf {z | ∃ g ∈ s, w.Shore (!d) g ∧ w.num d g = z}

theorem left_le {g : I} (hg : g ∈ s) (hh : w.Shore (!d) g) : w.left d s ≤ w.num d g :=
  Nat.sInf_le ⟨g,hg,hh,rfl⟩

namespace Round

variable {w} (r : w.Round) (area : Set ℕ) (i : I)

def Straddles := ∃ g ∈ s, r.On area d i g

def right := sInf {z | ∃ g ∈ s, r.On area d i g ∧ w.num d g = z}

variable {area d i s r} {t : Finset I} {H f : ℕ} {b : Budget}

theorem On.right_le {g : I} (ho : r.On area d i g) (hg : g ∈ s) :
    r.right d s area i ≤ w.num d g := Nat.sInf_le ⟨g,hg,ho,rfl⟩

theorem Straddles.endpoint (h : r.Straddles d s area i) :
    ∃ g ∈ s, r.On area d i g ∧ w.num d g = r.right d s area i := by
  obtain ⟨g,hg,ho⟩ := h
  exact Nat.sInf_mem (s := {z | ∃ g ∈ s, r.On area d i g ∧ w.num d g = z}) ⟨_,g,hg,ho,rfl⟩

theorem Straddles.greater (h : r.Straddles d s area i) (hi : w.Shore d i) :
    w.num d i < r.right d s area i := by
  obtain ⟨_,_,ho,he⟩ := h.endpoint
  exact he ▸ ho.strict hi

theorem west (hi : w.place i ∈ area) (hb : flat 1 ≤ b) (hc : (r.test area (!d) b i).Covers s) :
    w.left d s ≤ w.num d i ∧ ∃ g ∈ s, w.Shore (!d) g ∧ w.num d g = w.left d s := by
  obtain ⟨g,hg,ho⟩ := hits hi hb hc
  have hf := ho.info.2.2.1.forward
  have h₁ := w.reverse d i
  have h₂ := w.reverse d g
  have hh : w.num d g ≤ w.num d i := by unfold num at *; omega
  exact ⟨(w.left_le d s hg ho.info.1).trans hh,
    Nat.sInf_mem (s := {z | ∃ g ∈ s, w.Shore (!d) g ∧ w.num d g = z}) ⟨_,g,hg,ho.info.1,rfl⟩⟩

theorem falls_test (r : w.Round) (area : Set ℕ) (d : Bool) (b : Budget) :
    Trial.Falls w.rank (r.test area d b) := by
  rintro g path ⟨_,_,ht⟩ j hj
  exact (ht.member hj).2

theorem keys_inside (hc : (r.test area d b i).Covers s) (hm : (r.test area d b i).Minimal s)
    {g : I} (hg : g ∈ s) : w.place g ∈ area := by
  obtain ⟨l,t,⟨_,_,ht⟩,_⟩ := hm.essential hc hg
  exact (ht.member (by simp : g ∈ l ++ g :: t)).1

def core (r : w.Round) (area : Set ℕ) (d : Bool) (H f : ℕ) (i : I)
    (hi : w.place i ∈ area) (hH : 1 ≤ H) (hf : 2*H ≤ f) : Trial.Core w.rank where
  short := r.test area (!d) (flat H) i
  long := r.test area (!d) (flat f) i
  paths := r.paths area (flat H) i
  near := r.test area (!d) (flat H)
  far := r.test area (!d) (flat (f-H))
  inhabited := by
    obtain ⟨l,⟨j,hj,ht⟩,_⟩ := r.spine hi (!d)
    exact ⟨l,j,hj,ht.more (fun _ => hH)⟩
  includes := fun _ ⟨j,_,ht⟩ => ⟨j,ht⟩
  refines := test_mono _ _ _ _ (fun _ => by simp only [flat]; omega)
  transfer := transfers _ (fun _ => by simp only [Pi.add_apply,flat]; omega)
  nested := fun _ => test_mono _ _ _ _ (fun _ => by simp only [flat]; omega)
  falls := r.falls_test area (!d) (flat H)

variable {hi : w.place i ∈ area} {hH : 1 ≤ H} {hf : 2*H ≤ f}

theorem newer_left (hc : (r.core area d H f i hi hH hf).Cut s)
    (hn : (r.core area d H f i hi hH hf).Newer s t) : w.left d t < w.left d s := by
  have hh := (r.core area d H f i hi hH hf).refines _ hc.1
  obtain ⟨_,g,hg,hw,he⟩ := west hi (fun _ => hH) hh
  have inside := keys_inside hh hc.2 hg
  obtain ⟨j,hj,ho⟩ := hits inside (fun _ => show 1 ≤ f-H by omega) (hn.2.2 g hg).1
  have := ho.strict hw
  have := w.reverse d j
  have := w.reverse d g
  have := w.left_le d t hj ho.info.1
  omega

theorem newer_right (hn : (r.core area d H f i hi hH hf).Newer s t)
    (ht : r.Straddles d t area i) : r.right d s area i < r.right d t area i := by
  obtain ⟨g,hg,ho,he⟩ := ht.endpoint
  obtain ⟨j,hj,hh,hle⟩ := ho.first hg (fun _ => hH) hn.2.1
  exact (hh.right_le hj).trans_lt (hle.trans_eq he)

structure Links (r : w.Round) (d : Bool) (P : I → Prop) : Prop where
  east : ∀ i, r.mark i d → P (w.step i d)
  west : ∀ i, r.mark i (!d) →
    ∃ j, (j = i ∨ r.jump i (!d) j) ∧ w.Middle j ∧ w.live j ∧ P (w.step j d)

theorem Links.divert {P : I → Prop} (h : r.Links d P) {g j : I} {pre rest : List I}
    (ht : r.Trip area i j b (pre ++ g :: rest)) (hw : w.Shore (!d) g) :
    ∃ y l, P y ∧ w.Shore d y ∧ w.place y = w.place g ∧
      r.Trip area i y (b+flat 1) l ∧ l ⊆ pre ++ [g,y] := by
  obtain ⟨u,e,a,hpre,hu,hm,he,hb⟩ := ht.split rfl
  have med := r.middle _ _ hm
  have info := w.middle_step med.1 med.2 e
  have eq := w.shore_inj (he ▸ info.1) hw
  subst e
  obtain ⟨v,hv,hmed,hl,hp⟩ := h.west u hm
  have heq : w.layer v = w.layer u := hv.elim (fun e => by rw [e]) (fun h => (r.localJump _ _ _ h).2.1)
  have place : w.place v = w.place u := congrArg (· / 3) heq
  have pref : ∃ l, r.Trip area i v b l ∧ l ⊆ pre ++ [g] := by
    rcases hv with rfl | hj
    · exact ⟨pre,hpre.more (le_self_add.trans hb),fun _ hh => List.mem_append_left _ hh⟩
    · have hh := (hpre.append (.step hu ⟨med.2,.inr hj⟩)).more hb
      rw [charge,ite_eq_left hm,he] at hh
      exact ⟨_,hh,fun _ h => h⟩
  obtain ⟨l,ht',hs⟩ := pref
  have hy := w.middle_step hmed hl d
  have tail := Trip.step (place.symm ▸ hu) (r.basic hl d)
  refine ⟨_,_,hp,hy.1,hy.2.trans (place.trans (he ▸ info.2.symm)),ht'.append (tail.more ?_),?_⟩
  · intro x; simp only [atLayer,flat]; split <;> omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have := hs hx; simp_all only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false]; tauto
    · simp [(r.charge_mem.mp hx).2]

end Round
end OAI.Geometry.Hirsch.Layer.Board
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Ledger
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board

variable {I Ω : Type} [Fintype Ω] [Fintype I] {p : Law Ω} {pins : Pins p I}
  {n K : ℕ} {w : Board I n} {gamma alpha : ℝ} (gate : Trial.Gates pins w.place K gamma alpha)

structure Depths (K : ℕ) where
  step : ℕ
  pos : 1 ≤ step

namespace Depths

variable (D : Depths K)

def low := (K+2)*D.step
def near := D.low+1
def limit := (3*K+6)*D.near
def band := D.limit + (K+2)*D.step
def max := D.band+1+(K+2)*D.step

theorem order : D.step ≤ D.low ∧ 1 ≤ D.near ∧ 4*D.near ≤ D.limit ∧ D.limit ≤ D.band ∧ D.band < D.max := by
  have h := Nat.mul_le_mul_right D.step (by omega : 1 ≤ K+2)
  have h' := Nat.mul_le_mul_right D.near (by omega : 4 ≤ 3*K+6)
  simp only [low,near,limit,band,max] at *
  omega

end Depths

structure Ledger (old : w.Round) (area : Set ℕ) (d : Bool) (D : Depths K) (M A : ℝ) : Prop where
  link : 0 ≤ A
  mass : 0 ≤ M
  available : ∀ x g, w.place g ∈ area → ¬gate.bad g x →
    ∃ l ∈ old.test area (!d) (flat D.step) g, ∀ j ∈ l, j ∈ gate.pass x → w.place j = w.place g
  bounds : ∀ r : w.Round, r.Finer old → ∀ i, w.place i ∈ area → ∀ a b : Budget,
    a ≤ flat D.max → a + flat D.step ≤ b →
    gate.Bounds (gate.cuts (r.test area (!d) a i) (r.test area (!d) b i)) M A

namespace Ledger

variable {gate} {old r q : w.Round} {area : Set ℕ} {d : Bool} {D : Depths K} {M A : ℝ}

def tests (hr : r.Finer old) (i : I) (a b : Budget) (he : a ≤ flat D.max) (hb : a + flat D.step ≤ b) :
    Trial.Tests w.place D.max D.step :=
  { r.tests area (!d) i a b _ _ he hb with
    next := fun g => if w.place g ∈ area then old.test area (!d) (flat D.step) g else {[]}
    transfer := by
      rintro pre g rest ⟨j,_,ht⟩ s hc hn hg
      have hi := (ht.member (by simp : g ∈ pre ++ g :: rest)).1
      simp only [ite_eq_left hi]
      exact hr.test le_rfl _ (Round.transfers _ hb pre g rest ⟨j,ht⟩ s hc hn hg)
    nextBound := by
      intro g
      split
      · exact fun l ⟨_,_,ht⟩ x => ht.bound x
      · rintro l rfl x; simp [Trial.keysAt] }

omit [Fintype I] in
theorem serves (hr : r.Finer old) (i : I) (a b : Budget) (he : a ≤ flat D.max) (hb : a + flat D.step ≤ b)
    (hav : ∀ x g, w.place g ∈ area → ¬gate.bad g x →
      ∃ l ∈ old.test area (!d) (flat D.step) g, ∀ j ∈ l, j ∈ gate.pass x → w.place j = w.place g) :
    gate.Serves (tests (area := area) (d := d) hr i a b he hb) := by
  intro x g hh
  simp only [tests]
  split
  · exact hav x g ‹_› hh
  · exact ⟨[],rfl,by simp⟩

theorem make {U : ℝ} (hg : 0 < gamma) (ha : 0 ≤ alpha) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (change : ∀ z, Nonempty (gate.Resample z))
    (hm : (Trial.Tests.capacity K D.max D.step : ℝ)*U ≤ gamma*M)
    (hl : (Trial.Tests.capacity K D.max D.step : ℝ)*(alpha+(K*D.max+D.step+1)*pins.rate) ≤ gamma*A)
    (hav : ∀ x g, w.place g ∈ area → ¬gate.bad g x →
      ∃ l ∈ old.test area (!d) (flat D.step) g, ∀ j ∈ l, j ∈ gate.pass x → w.place j = w.place g)
    (cap : ∀ i, w.place i ∈ area → p.prob (fun x => (old.test area (!d) (flat D.step) i).Covers (gate.pass x)) ≤ U) :
    Ledger gate old area d D M A := by
  refine ⟨hA,hM,hav,fun r hr i hi a b he hb => ?_⟩
  apply Trial.Gates.bounds (serves hr i a b he hb hav) hg ha change _ hm hl
  exact (p.mono fun x h => hr.test (le_add_self.trans hb) _ h).trans (cap i hi)

variable (L : Ledger gate old area d D M A) {i : I} {f : ℕ} {b : Budget} {s : Finset I}

def book (_L : Ledger gate old area d D M A) (r : w.Round) (i : I) (b : Budget) :=
  gate.cuts (r.test area (!d) (flat D.near) i) (r.test area (!d) b i)

theorem mem : s ∈ L.book r i b ↔ s.card ≤ K ∧ (r.test area (!d) b i).Covers s ∧
    (r.test area (!d) (flat D.near) i).Minimal s ∧ gate.Possible s := gate.mem_cuts

theorem sub {a : Budget} (h : a ≤ b) : L.book r i b ⊆ L.book r i a := by
  intro s hs
  obtain ⟨hk,hc,hm,hp⟩ := L.mem.mp hs
  exact L.mem.mpr ⟨hk,Round.test_mono _ _ _ _ h _ hc,hm,hp⟩

def loss (_L : Ledger gate old area d D M A) := (K+1)*A*M
def key (_L : Ledger gate old area d D M A) := (1+A)*pins.rate
def beta := 2*M * (K*(L.key+L.loss))

theorem positive : 0 ≤ L.loss ∧ 0 ≤ L.key ∧ 0 ≤ L.beta := by
  have := L.link
  have := L.mass
  have := pins.pos
  unfold beta key loss
  constructor
  · positivity
  constructor <;> positivity

theorem bound (hr : r.Finer old) (hi : w.place i ∈ area) (hb : flat (2*D.near) ≤ b) :
    gate.Bounds (L.book r i b) M A := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := D.order
  apply L.bounds r hr i hi
  · exact fun _ => show D.near ≤ D.max by omega
  · apply le_trans _ hb
    intro x; simp only [Pi.add_apply,flat,Depths.near]; omega

theorem discard {B : Finset (Finset I)} (hb : gate.Bounds B M A) (hr : r.Finer old)
    (hi : w.place i ∈ area) (hf : D.low ≤ f) :
    pins.mass (B.filter fun t => ¬(r.test area (!d) (flat f) i).Minimal t) ≤ L.loss := by
  let paths := fun j => r.test area (!d) (flat ((j+1)*D.step)) i
  apply le_trans _ (hb.loss L.link paths (by
    intro j hj
    apply Trial.Gates.Bounds.mass (L.bounds r hr i hi _ _ ?_ ?_)
    · have := Nat.mul_le_mul_right D.step (by omega : j+1 ≤ K+2)
      exact fun _ => show (j+1)*D.step ≤ D.max by unfold Depths.max; omega
    · intro x; simp only [Pi.add_apply,flat,add_mul,one_mul]; omega))
  apply pins.mass_mono
  intro s hs
  obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨hs,fun hm => hn fun t ht hc =>
    hm _ ht (Round.test_mono _ _ _ _ (fun _ => hf) _ hc)⟩

def core (_L : Ledger gate old area d D M A) (r : w.Round) (hi : w.place i ∈ area)
    (hf : 2*D.near ≤ f) := r.core area d D.near f i hi D.order.2.1 hf

theorem cut (hi : w.place i ∈ area) (hf : 2*D.near ≤ f) (hs : s ∈ L.book r i (flat f)) :
    (L.core r hi hf).Cut s := ⟨(L.mem.mp hs).2.1,(L.mem.mp hs).2.2.1⟩

theorem bad (hr : r.Finer old) (hi : w.place i ∈ area) (hf : 2*D.near ≤ f)
    {B C : Finset (Finset I)} (hB : B ⊆ L.book r i (flat f)) (hC : C ⊆ L.book r i (flat f)) :
    pins.pairMass B C (fun s t => ¬(L.core r hi hf).Good s t) ≤ L.beta := by
  let c := L.core r hi hf
  let list := L.book r i (flat f)
  have hb := L.bound hr hi (show flat (2*D.near) ≤ flat f from fun _ => hf)
  have hs : ∀ s ∈ list, ∀ g ∈ s, w.place g ∈ area := fun _ h _ hg =>
    Round.keys_inside (c.refines _ (L.cut hi hf h).1) (L.cut hi hf h).2 hg
  have hbad := c.bad_pairs pins list L.positive.2.1 L.positive.1
    (fun _ h => (L.mem.mp h).1) hb.key
    (fun g hg => L.discard hb hr (by obtain ⟨s,h,hg⟩ := hg; exact hs s h g hg) (Nat.le_succ _))
  refine ((pins.pair_mono hB hC (fun _ _ _ _ h => h)).trans hbad).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb.mass (by norm_num))
    (mul_nonneg (by positivity) (add_nonneg L.positive.2.1 L.positive.1))

end Ledger
end OAI.Geometry.Hirsch.Layer.Board
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Switch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer

variable {I Ω : Type} [Fintype Ω] {p : Law Ω} {pins : Pins p I}

theorem Pins.split_mass (pins : Pins p I) (B : Finset (Finset I)) (P : Finset I → Prop) [DecidablePred P] :
    pins.mass B ≤ pins.mass (B.filter P) + pins.mass (B.filter fun s => ¬P s) := by
  apply le_trans _ (pins.mass_union ..)
  apply pins.mass_mono
  intro s hs; simp [hs]; tauto

theorem Pins.retain (pins : Pins p I) {B C : Finset (Finset I)} (P : Finset I → Prop) [DecidablePred P]
    {loss : ℝ} (sub : B ⊆ C) (hb : pins.mass (C.filter fun s => ¬P s) ≤ loss) :
    pins.mass B ≤ pins.mass (B.filter P) + loss :=
  (pins.split_mass B P).trans (add_le_add_right ((pins.mass_mono (Finset.filter_subset_filter _ sub)).trans hb) _)

namespace Board.Ledger

variable [Fintype I] {n K : ℕ} {w : Board I n} {gamma alpha : ℝ} {gate : Trial.Gates pins w.place K gamma alpha}
  {old r : w.Round} {area : Set ℕ} {d : Bool} {D : Depths K} {M A : ℝ}
  (L : Ledger gate old area d D M A) {i y : I} {s t : Finset I} {f scale : ℕ}

def close (i : I) (scale : ℕ) := (L.book old i (flat (4*D.near))).filter fun t =>
  ∃ g ∈ t, old.On area d i g ∧ w.left d t + scale ≤ w.num d g ∧ 4*w.num d g ≤ 4*w.num d i + scale

theorem force_charge (hr : r.Finer old) (hi : w.place i ∈ area) (hscale : 0 < scale)
    (ht : t ∈ L.book r i (flat (4*D.near))) (ht' : t ∈ L.book old i (flat (4*D.near)))
    (hs : s ∈ L.close i scale) (hleft : 4*w.num d i ≤ 4*w.left d t + scale)
    (hg : (L.core old hi (by omega : 2*D.near ≤ 4*D.near)).Good t s) :
    r.Straddles d t area i ∧ 4*r.right d t area i ≤ 4*w.num d i + scale := by
  obtain ⟨hs,g,hgs,ho,h₁,h₂⟩ := Finset.mem_filter.mp hs
  have hH := D.order.2.1
  have hf : 2*D.near ≤ 4*D.near := by omega
  let c := L.core old hi hf
  have newer : c.Newer t s := by
    rcases hg.order (L.cut hi hf ht') (L.cut hi hf hs) with hh | hh
    · exact hh
    · have := Round.newer_left (L.cut hi hf hs) hh
      omega
  obtain ⟨l,b,hp,hb,hh⟩ := r.trace ho.info.2.2.1
  have hit : Trial.Hit t l := by
    by_contra miss
    have small : b ≤ flat 1 := le_self_add.trans (hb.le.trans (w.ahead_one d i))
    have cost : b + flat D.near ≤ flat (4*D.near) := by
      intro x; have := small x; simp only [flat,Pi.add_apply] at *; omega
    have cover := hr.test le_rfl _ (hp.carry miss (L.mem.mp ht).2.1 cost)
    obtain ⟨j,hj⟩ := (c.refines _ (L.cut hi hf ht').1).nonempty c.inhabited
    exact (c.falls.older cover (hg.2.2 g hgs) j hj).not_gt ((newer.2.2 j hj).2 g hgs)
  obtain ⟨j,hj,hjt⟩ := hit
  obtain ⟨ho',hle⟩ := hh j hj
  have hnum : w.num d j ≤ w.num d g := Nat.div_le_div_right hle
  have := ho'.right_le hjt
  exact ⟨⟨j,hjt,ho'⟩,by omega⟩

def Cohort (_L : Ledger gate old area d D M A) (r : w.Round) (i : I) (scale : ℕ) (B : Finset (Finset I)) :=
  (∀ s ∈ B, r.Straddles d s area i ∧ w.left d s + scale ≤ r.right d s area i) ∧
  ∀ s ∈ B, ∀ t ∈ B, 4*w.left d s ≤ 4*w.left d t + scale ∧
    4*r.right d t area i ≤ 4*r.right d s area i + scale

set_option maxHeartbeats 600000 in
theorem shift (hr : r.Finer old) (hi : w.place i ∈ area) (hf : 9*D.near ≤ f)
    {B : Finset (Finset I)} (hB : B ⊆ L.book r i (flat f)) (hc : L.Cohort r i scale B)
    (hscale : 0 < scale) {theta : ℝ} (hth : 0 < theta) (hbeta : 3*L.beta < theta^2)
    (hm : 3*(theta+L.loss) ≤ pins.mass B)
    {P : I → Prop} (link : r.Links d P)
    (stable : ∀ u y, w.place u ∈ area → w.place y ∈ area → P u → P y → theta ≤ pins.mass (L.close u scale) → theta ≤ pins.mass (L.close y scale)) :
    ∃ y C, w.place y ∈ area ∧ w.Shore d y ∧ C ⊆ B ∧ C ⊆ L.book r y (flat (f-3*D.near)) ∧
      pins.mass B / 3 ≤ pins.mass C + L.key + L.loss + theta ∧
      ∀ t ∈ C, r.Straddles d t area y ∧ r.right d t area y < r.right d t area i := by
  have hH := D.order.2.1
  have hf' : 2*D.near ≤ f := by omega
  let c := L.core r hi hf'
  have bound := L.bound hr hi (show flat (2*D.near) ≤ flat f from fun _ => hf')
  have big : 3*L.beta < (pins.mass B)^2 := by nlinarith [L.positive.1]
  obtain ⟨s,hs,hheavy⟩ := (c.heavy pins B (fun t ht => L.cut hi hf' (hB ht)) (L.bad hr hi hf' hB hB) big).1
  let older := B.filter (c.Newer s)
  change pins.mass B / 3 < pins.mass older at hheavy
  have sub : older ⊆ L.book r i (flat f) := (Finset.filter_subset ..).trans hB
  have sc := L.cut hi hf' (hB hs)
  obtain ⟨u,hus,hu,heu⟩ := (hc.1 s hs).1.endpoint
  have pu : P u := by
    obtain ⟨v,_,_,hv,he⟩ := hu
    exact he ▸ link.east _ hv
  let keep := fun j t => (old.test area (!d) (flat D.near) j).Minimal t
  have loss : ∀ j, w.place j ∈ area → pins.mass ((L.book r i (flat f)).filter fun t => ¬keep j t) ≤ L.loss :=
    fun _ hj => L.discard bound (.refl old) hj (Nat.le_succ _)
  have east : theta ≤ pins.mass (L.close u scale) := by
    have err := pins.retain (keep u) sub (loss u hu.info.2.1)
    have incl : older.filter (keep u) ⊆ L.close u scale := by
      intro t ht
      obtain ⟨ht,hm⟩ := Finset.mem_filter.mp ht
      obtain ⟨ht,hn⟩ := Finset.mem_filter.mp ht
      obtain ⟨hk,_,_,hp⟩ := L.mem.mp (hB ht)
      have cov := hr.test (show flat (4*D.near) ≤ flat (f-D.near) from fun _ => by simp only [flat]; omega)
        _ (hn.2.2 u hus).1
      obtain ⟨g,hg,ho,he⟩ := (hc.1 t ht).1.endpoint
      have hlt := Round.newer_right hn (hc.1 t ht).1
      have ho' := hr.on (ho.later hu.info.2.2.1 (by omega))
      have h₁ := (hc.1 t ht).2
      have h₂ := (hc.2 s hs t ht).2
      exact Finset.mem_filter.mpr ⟨L.mem.mpr ⟨hk,cov,hm,hp⟩,g,hg,ho',by omega,by omega⟩
    linarith [pins.mass_mono incl]
  have sh := c.refines _ sc.1
  obtain ⟨_,g,hgs,hgw,heg⟩ := Round.west hi (fun _ => hH) sh
  obtain ⟨pre,rest,hh,hn⟩ := sc.2.essential sh hgs
  obtain ⟨j,_,htrip⟩ := hh
  obtain ⟨y,l,py,hy,he,hpath,hl⟩ := link.divert htrip hgw
  have hey : w.num d y = w.left d s := ((w.same d y g).mpr he).trans heg
  have hyi := he.symm ▸ Round.keys_inside sh sc.2 hgs
  have hybit := stable u y hu.info.2.1 hyi pu py east
  let free := older.filter (y ∉ ·)
  let both := free.filter (keep y)
  have hfree : free ⊆ older := Finset.filter_subset ..
  have hboth : both ⊆ free := Finset.filter_subset ..
  have err₁ : pins.mass older ≤ pins.mass free + L.key := by
    apply pins.retain (fun t => y ∉ t) sub
    simpa only [not_not,key] using bound.key y
  have err₂ := pins.retain (keep y) (hfree.trans sub) (loss y hyi)
  change pins.mass free ≤ pins.mass both + L.loss at err₂
  have moved : ∀ t ∈ both, t ∈ L.book r y (flat (f-3*D.near)) ∧ t ∈ L.book old y (flat (4*D.near)) := by
    intro t h
    obtain ⟨ht,hm⟩ := Finset.mem_filter.mp h
    obtain ⟨ht,hyt⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht,hnew⟩ := Finset.mem_filter.mp ht
    obtain ⟨hk,hcov,_,hp⟩ := L.mem.mp (hB ht)
    have miss := hnew.2.1.missed ⟨j,htrip⟩ hn
    have avoid : ¬Trial.Hit t l := by
      rintro ⟨v,hv,hvt⟩
      rcases List.mem_append.mp (hl hv) with hv | hv
      · exact miss ⟨v,hv,hvt⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl | rfl
        · exact Finset.disjoint_left.mp hnew.1.1 hgs hvt
        · exact hyt hvt
    have cost : flat D.near + flat 1 + flat (f-3*D.near) ≤ flat f :=
      fun _ => by simp only [flat,Pi.add_apply]; omega
    have cov := hpath.carry avoid hcov cost
    exact ⟨L.mem.mpr ⟨hk,cov,fun a ha hh => hm _ ha (hr.test le_rfl _ hh),hp⟩,
      L.mem.mpr ⟨hk,hr.test (fun _ => by simp only [flat]; omega) _ cov,hm,hp⟩⟩
  let c' := L.core old hyi (by omega : 2*D.near ≤ 4*D.near)
  let good := fun t => ∃ a ∈ L.close y scale, c'.Good t a
  let C := both.filter good
  have err₃ : pins.mass both ≤ pins.mass C + theta := by
    apply pins.retain good Finset.Subset.rfl
    have hb := L.bad (.refl old) hyi (by omega : 2*D.near ≤ 4*D.near)
      (fun _ h => (moved _ h).2) (show L.close y scale ⊆ _ from Finset.filter_subset ..)
    have hexc := (pins.pair_exception (P := fun t a => ¬c'.Good t a) both (L.close y scale)).trans hb
    have hhx : pins.mass (both.filter fun t => ¬good t) * pins.mass (L.close y scale) ≤ L.beta := by
      apply le_trans _ hexc
      apply mul_le_mul_of_nonneg_right _ (pins.mass_nonneg _)
      apply pins.mass_mono
      intro t ht
      simpa [good] using ht
    by_contra! hh
    have hh' := mul_lt_mul_of_pos_right hh hth
    have hh'' := mul_le_mul_of_nonneg_left hybit (le_trans hth.le hh.le)
    have low := (hh'.trans_le hh'').trans_le hhx

    nlinarith only [low,hbeta,L.positive.2.2]
  have sub' : C ⊆ older := (Finset.filter_subset ..).trans (hboth.trans hfree)
  refine ⟨y,C,hyi,hy,sub'.trans (Finset.filter_subset ..),fun _ h => (moved _ (Finset.mem_filter.mp h).1).1,
    by linarith,?_⟩
  intro t ht
  obtain ⟨ht',hnew⟩ := Finset.mem_filter.mp (sub' ht)
  obtain ⟨ht,a,ha,hg⟩ := Finset.mem_filter.mp ht
  obtain ⟨hm,ho⟩ := moved t ht
  have hleft := (hc.2 s hs t ht').1
  obtain ⟨hh,hnear⟩ := L.force_charge hr hyi hscale (L.sub (fun _ => by simp only [flat]; omega) hm) ho ha (by omega) hg
  have hlt := Round.newer_right hnew (hc.1 t ht').1
  have hgap := (hc.1 s hs).2
  exact ⟨hh,by omega⟩

end Board.Ledger
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Straddlers
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board.Ledger

theorem scale_exists {a x h : ℕ} (hx : 0 < x) (hb : x < a^h) :
    ∃ j : Fin h, a^j.val ≤ x ∧ x < a*a^j.val := by
  induction h with
  | zero => simp at hb; omega
  | succ h ih =>
    by_cases he : x < a^h
    · obtain ⟨j,hj⟩ := ih he
      exact ⟨j.castSucc,hj⟩
    · exact ⟨Fin.last h,Nat.le_of_not_gt he,by simpa [pow_succ'] using hb⟩

abbrev Box (a h : ℕ) := Fin h × Fin (4*a) × Fin (4*a)

def Box.fits {a h : ℕ} (box : Box a h) (l v r : ℕ) :=
  let s := a^box.1.val
  l+s ≤ r ∧
  4*l + box.2.1.val*s ≤ 4*v ∧ 4*v ≤ 4*l + box.2.1.val*s+s ∧
  4*v + box.2.2.val*s ≤ 4*r ∧ 4*r ≤ 4*v + box.2.2.val*s+s

theorem Box.exists_fits {a h l v r : ℕ} (ha : 0 < a) (hl : l ≤ v) (hr : v < r) (hn : r < a^h) :
    ∃ box : Box a h, box.fits l v r := by
  obtain ⟨j,hj,he⟩ := scale_exists (a := a) (h := h) (x := r-l) (by omega) (by omega)
  let s := a^j.val
  have hs : 0 < s := pow_pos ha _
  have choose : ∀ k ≤ r-l, ∃ z : Fin (4*a), z.val*s ≤ 4*k ∧ 4*k ≤ z.val*s+s := by
    intro k hk
    have small : 4*k < (4*a)*s := by rw [mul_assoc]; change r-l < a*s at he; omega
    have hb := Nat.div_mul_le_self (4*k) s
    have hmod := Nat.mod_lt (4*k) hs
    have hid := Nat.mod_add_div (4*k) s
    rw [mul_comm s] at hid
    exact ⟨⟨4*k/s,(Nat.div_lt_iff_lt_mul hs).mpr small⟩,hb,by dsimp; omega⟩
  obtain ⟨p,hp,hp'⟩ := choose (v-l) (by omega)
  obtain ⟨q,hq,hq'⟩ := choose (r-v) (by omega)
  refine ⟨(j,p,q),?_⟩
  dsimp only [fits,s] at *
  omega

variable {I Ω : Type} [Fintype Ω] [Fintype I] {p : Law Ω} {pins : Pins p I}
  {n K : ℕ} {w : Board I n} {gamma alpha : ℝ} {gate : Trial.Gates pins w.place K gamma alpha}
  {old r : w.Round} {area : Set ℕ} {d : Bool} {D : Depths K} {M A : ℝ}
  (L : Ledger gate old area d D M A)

def colors (a h : ℕ) (theta : ℝ) (i : I) (j : Fin h) : Bool :=
  decide (theta ≤ pins.mass (L.close i (a^j.val)))

def factor (a h : ℕ) : ℝ := 1 + 9*Fintype.card (Box a h)

def remaining (r : w.Round) (area : Set ℕ) (d : Bool) (i : I) (s : Finset I) :=
  s.filter fun g => w.num d g ≤ r.right d s area i

omit [Fintype I] in
theorem drops {i y : I} {s : Finset I} (hs : r.Straddles d s area i)
    (h : r.right d s area y < r.right d s area i) :
    (remaining r area d y s).card < (remaining r area d i s).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro g hg
    obtain ⟨hg,hg'⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨hg,hg'.trans h.le⟩
  · intro he
    obtain ⟨g,hg,_,he'⟩ := hs.endpoint
    have hh : g ∈ remaining r area d i s := Finset.mem_filter.mpr ⟨hg,he'.le⟩
    rw [← he] at hh
    exact h.not_ge (he' ▸ (Finset.mem_filter.mp hh).2)

theorem straddlers (hr : r.Finer old) {a h : ℕ} (ha : 0 < a) (hn : n ≤ a^h)
    {theta : ℝ} (hth : 0 < theta) (hbeta : 3*L.beta < theta^2) (herr : L.key+L.loss ≤ theta)
    {color : Fin h → Bool} (link : r.Links d (fun u => w.place u ∈ area → L.colors a h theta u = color))
    {i : I} (hi : w.place i ∈ area) (he : w.Shore d i) :
    pins.mass ((L.book r i (flat D.limit)).filter (fun s => r.Straddles d s area i)) ≤ factor a h ^ K * theta := by
  have hF : 1 ≤ factor a h := by unfold factor; exact le_add_of_nonneg_right (by positivity)
  have aux : ∀ k i, w.place i ∈ area → w.Shore d i → ∀ B ⊆ L.book r i (flat ((3*k+6)*D.near)),
      (∀ s ∈ B, r.Straddles d s area i ∧ (remaining r area d i s).card ≤ k) →
      pins.mass B ≤ factor a h ^ k * theta := by
    intro k
    induction k with
    | zero =>
      intro i _ _ B _ hB
      have empty : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
        intro s hs
        obtain ⟨hs,hk⟩ := hB s hs
        obtain ⟨g,hg,_,he⟩ := hs.endpoint
        have hh : (remaining r area d i s).Nonempty := ⟨g,Finset.mem_filter.mpr ⟨hg,he.le⟩⟩
        exact hh.card_pos.not_ge hk)
      simp [empty,Pins.mass,hth.le]
    | succ k ih =>
      intro i hi he B hB hb
      let f := (3*(k+1)+6)*D.near
      have hf : 9*D.near ≤ f := Nat.mul_le_mul_right _ (by omega)
      have heq : f-3*D.near = (3*k+6)*D.near := by
        have : f = (3*k+6)*D.near + 3*D.near := by unfold f; ring
        omega
      let group := fun box : Box a h => B.filter fun s => box.fits (w.left d s) (w.num d i) (r.right d s area i)
      have split : pins.mass B ≤ ∑ box, pins.mass (group box) := by
        apply pins.mass_cover
        intro s hs
        have cov := (L.mem.mp (hB hs)).2.1
        have h₁ := (Round.west hi (show flat 1 ≤ flat f from fun _ => by
          have := D.order.2.1; simp only [flat]; omega) cov).1
        have h₂ := (hb _ hs).1.greater he
        obtain ⟨g,_,_,hg⟩ := (hb _ hs).1.endpoint
        obtain ⟨box,hbox⟩ := Box.exists_fits ha h₁ h₂ (hg ▸ (w.num_lt d g).trans_le hn)
        exact ⟨box,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hs,hbox⟩⟩
      have low : theta ≤ factor a h^k * theta := le_mul_of_one_le_left hth.le (one_le_pow₀ hF)
      have each : ∀ box : Box a h, pins.mass (group box) ≤ 9*(factor a h^k*theta) := by
        intro box
        let scale := a^box.1.val
        have sub : group box ⊆ B := Finset.filter_subset ..
        have hc : L.Cohort r i scale (group box) := by
          refine ⟨fun s hs => ⟨(hb _ (sub hs)).1,(Finset.mem_filter.mp hs).2.1⟩,?_⟩
          intro s hs t ht
          have lhs := (Finset.mem_filter.mp hs).2
          have rhs := (Finset.mem_filter.mp ht).2
          unfold Box.fits at lhs rhs
          dsimp only [scale] at *
          omega
        by_cases hm : 3*(theta+L.loss) ≤ pins.mass (group box)
        swap
        · linarith [L.positive.2.1]
        obtain ⟨y,C,hy,hey,hsub,hcov,hkeep,hdrop⟩ :=
          L.shift hr hi hf (sub.trans hB) hc (pow_pos ha _) hth hbeta hm link (by
            intro u y hui hyi hu hy
            have eq := congrFun ((hu hui).trans (hy hyi).symm) box.1
            intro hu'
            have he : L.colors a h theta u box.1 = true := decide_eq_true hu'
            exact of_decide_eq_true (eq.symm.trans he))
        rw [heq] at hcov
        have high := ih y hy hey C hcov (by
          intro s hs
          obtain ⟨hold,hk⟩ := hb _ (sub (hsub hs))
          obtain ⟨hnew,hlt⟩ := hdrop _ hs
          exact ⟨hnew,Nat.lt_succ_iff.mp ((drops hold hlt).trans_le hk)⟩)
        linarith
      calc
        _ ≤ ∑ box, pins.mass (group box) := split
        _ ≤ ∑ _ : Box a h, 9*(factor a h^k*theta) := Finset.sum_le_sum fun b _ => each b
        _ ≤ _ := by
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_succ]
          have he : factor a h = 1 + 9*Fintype.card (Box a h) := rfl
          calc
            _ ≤ (factor a h)*(factor a h^k*theta) := by
              rw [← mul_assoc]; gcongr; linarith
            _ = _ := by ring
  apply aux K i hi he _ (Finset.filter_subset ..)
  intro s hs
  obtain ⟨hs,hstr⟩ := Finset.mem_filter.mp hs
  exact ⟨hstr,(Finset.card_filter_le ..).trans (L.mem.mp hs).1⟩

end OAI.Geometry.Hirsch.Layer.Board.Ledger
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Bands
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board

variable {I Ω : Type} [Fintype Ω] [Fintype I] {p : Law Ω} {pins : Pins p I}
  {n K : ℕ} {w : Board I n} {gamma alpha : ℝ} {gate : Trial.Gates pins w.place K gamma alpha}
  {old r : w.Round} {area : Set ℕ} {d : Bool} {D : Depths K} {M A : ℝ}
  (L : Ledger gate old area d D M A) {i j : I} {s : Finset I}

theorem Ray.last (hi : w.place i ∈ area) :
    ∃ j, w.place j ∈ area ∧ w.Ray area d i j ∧
      ∀ g, w.place g ∈ area → w.Ray area d i g → w.Ray area d g j := by
  let keys := Finset.univ.filter fun g => w.place g ∈ area ∧ w.Ray area d i g
  have ne : keys.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,.self⟩⟩
  obtain ⟨j,hj,hm⟩ := keys.exists_max_image (w.loc d) ne
  obtain ⟨_,hj,hr⟩ := Finset.mem_filter.mp hj
  exact ⟨j,hj,hr,fun g hg ht => ht.ordered hr (hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg,ht⟩))⟩

omit [Fintype I] in
theorem Round.missed_ray (hr : w.Ray area d i j) (hn : ¬r.Straddles d s area i) :
    ∃ path b, r.Trip area i j b path ∧ b + w.ahead d j = w.ahead d i ∧ ¬Trial.Hit s path := by
  obtain ⟨l,b,ht,hb,hh⟩ := r.trace hr
  exact ⟨l,b,ht,hb,fun ⟨g,hg,hm⟩ => hn ⟨g,hm,(hh _ hg).1⟩⟩

namespace Ledger

def depth (_L : Ledger gate old area d D M A) (i : I) := flat D.band + w.ahead d i

def band (r : w.Round) (i : I) := L.book r i (L.depth i)

theorem range_depth (i : I) : flat D.band ≤ L.depth i ∧ L.depth i ≤ flat (D.band+1) :=
  ⟨le_self_add,fun _ => Nat.add_le_add_left (w.ahead_one d i _) _⟩

theorem base : 2*D.near ≤ D.limit := by have := D.order; omega

theorem band_sub : L.band r i ⊆ L.book r i (flat D.limit) :=
  L.sub ((show flat D.limit ≤ flat D.band from fun _ => D.order.2.2.2.1).trans (L.range_depth i).1)

theorem persists (hs : s ∈ L.band r i) (hn : ¬r.Straddles d s area i)
    (hm : (r.test area (!d) (flat D.low) j).Minimal s) {g : I}
    (hg : w.Ray area d i g) (hj : w.Ray area d g j) : s ∈ L.band r g := by
  obtain ⟨hk,hc,_,hp⟩ := L.mem.mp hs
  obtain ⟨l,b,ht,hb,hmiss⟩ := Round.missed_ray hg hn
  have cost : b + L.depth g ≤ L.depth i := by unfold depth; rw [add_left_comm,hb]
  refine L.mem.mpr ⟨hk,ht.carry hmiss hc cost,fun t hts hc => ?_,hp⟩
  have miss : ¬r.Straddles d t area g := fun ⟨v,hv,ho⟩ => hn ⟨v,hts.subset hv,ho.extend hg⟩
  obtain ⟨l,b,ht,hb,hmiss⟩ := Round.missed_ray hj miss
  apply hm t hts
  apply ht.carry hmiss hc
  have small : b ≤ flat 1 := le_self_add.trans (hb.le.trans (w.ahead_one d g))
  intro x; have := small x
  simp only [Pi.add_apply,flat,Depths.near] at *; omega

theorem common (hr : r.Finer old) (hi : w.place i ∈ area) {err : ℝ}
    (he : pins.mass ((L.book r i (flat D.limit)).filter (fun s => r.Straddles d s area i)) ≤ err) :
    ∃ B ⊆ L.band r i, pins.mass (L.band r i) ≤ pins.mass B + err + L.loss ∧
      ∀ g, w.place g ∈ area → w.Ray area d i g → B ⊆ L.band r g := by
  obtain ⟨j,hj,hij,hh⟩ := Ray.last (d := d) hi
  let free := (L.band r i).filter fun s => ¬r.Straddles d s area i
  let keep := (r.test area (!d) (flat D.low) j).Minimal
  let B := free.filter keep
  have sub : free ⊆ L.band r i := Finset.filter_subset ..
  have first : pins.mass (L.band r i) ≤ pins.mass free + err := by
    apply pins.retain (fun s => ¬r.Straddles d s area i) L.band_sub
    simpa only [not_not] using he
  have hb := L.bound hr hi (show flat (2*D.near) ≤ flat D.limit from fun _ => base)
  have second := pins.retain keep (sub.trans L.band_sub) (L.discard hb hr hj le_rfl)
  refine ⟨B,(Finset.filter_subset ..).trans sub,by unfold B; linarith,?_⟩
  intro g hg ht s hs
  obtain ⟨hs,hm⟩ := Finset.mem_filter.mp hs
  obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hs
  exact L.persists hs hn hm ht (hh _ hg ht)

theorem barriers (hr : r.Finer old) (hi : w.place i ∈ area) {err b : ℝ}
    (he : pins.mass ((L.book r i (flat D.limit)).filter (fun s => r.Straddles d s area i)) ≤ err)
    (hb : b ≤ pins.mass (L.band r i)) (hpos : 0 < b) (herr : err + L.loss ≤ b/4)
    (hbeta : 12*L.beta < b^2) :
    ∃ t ∈ L.band r i, ∃ B, b/4 ≤ pins.mass B ∧
      (∀ g, w.place g ∈ area → w.Ray area d i g → B ⊆ L.band r g) ∧
      ∀ s ∈ B, s.Nonempty ∧ ∀ g ∈ s, ∀ j ∈ t, w.rank j < w.rank g := by
  obtain ⟨C,hC,hm,hall⟩ := L.common hr hi he
  have big : 3*L.beta < (pins.mass C)^2 := by nlinarith
  let c := L.core r hi (base (D := D))
  have sub := hC.trans L.band_sub
  have hs : ∀ s ∈ C, c.Cut s := fun _ h => L.cut hi base (sub h)
  obtain ⟨t,ht,hh⟩ := (c.heavy pins C hs (L.bad hr hi base sub sub) big).2
  refine ⟨t,hC ht,_,le_trans (by linarith) hh.le,fun g hg ht => (Finset.filter_subset ..).trans (hall g hg ht),?_⟩
  intro s h
  obtain ⟨h,hn⟩ := Finset.mem_filter.mp h
  exact ⟨(c.refines _ (hs _ h).1).nonempty c.inhabited,fun g hg => (hn.2.2 g hg).2⟩

end Ledger
end OAI.Geometry.Hirsch.Layer.Board
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_SpineBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer

variable {I Ω : Type} [Fintype Ω] [Fintype I] {p : Law Ω} {pins : Pins p I}

omit [Fintype I] in
theorem Pins.extra_hit (pins : Pins p I) (s t : Finset I) (hd : Disjoint t s) :
    p.prob (fun x => s ⊆ pins.success x ∧ ∃ g ∈ t, g ∈ pins.success x) ≤ t.card * pins.rate * pins.weight s :=
  pins.extra s t (fun _ h => Finset.disjoint_left.mp hd h)



namespace Board.Ledger

variable {n K : ℕ} {w : Board I n} {gamma alpha : ℝ} {gate : Trial.Gates pins w.place K gamma alpha}
  {old r : w.Round} {area : Set ℕ} {d : Bool} {D : Depths K} {M A : ℝ}
  (L : Ledger gate old area d D M A) {i j : I} {s : Finset I} {fresh : Pins p I} (draw : gate.Draw fresh)

def sharp (_L : Ledger gate old area d D M A) (b : Budget) := b + flat ((K+2)*D.step)

def error (U : ℝ) (z : ℝ) := Trial.Tests.capacity K D.max D.step * U * z^K + (K+1)*L.loss

theorem extract (hr : r.Finer old) (hi : w.place i ∈ area) {b : Budget} (hb : b ≤ flat (D.band+1))
    {U : ℝ} (hu : p.prob (fun x => (old.test area (!d) (flat D.step) i).Covers (draw.available x)) ≤ U) :
    p.prob (fun x => (r.test area (!d) (L.sharp b) i).Covers (draw.thin x) ∧
      ¬∃ s ∈ L.book r i b, s ⊆ draw.thin x) ≤ L.error U fresh.rate := by
  let a := fun j => b + flat (j*D.step)
  have zero : a 0 = b := by ext; simp [a,flat]
  have next : ∀ j, a j + flat D.step ≤ a (j+1) := by
    intro j x; simp [a,flat,add_mul,add_assoc]
  have bound : ∀ j ≤ K+2, a j ≤ flat D.max := by
    intro j hj x
    exact Nat.add_le_add (hb x) (Nat.mul_le_mul_right _ hj)
  let paths := fun j => r.test area (!d) (a j) i
  have hs := serves hr i _ _ (bound (K+1) (by omega)) (next (K+1)) L.available
  have he := draw.extract hs (r.test area (!d) (flat D.near) i) paths
    (fun j _ => Round.test_mono _ _ _ _ (by rw [zero]; exact le_self_add))
    (fun _ h => h)
    (fun j hj => L.discard (L.bounds _ hr _ hi _ _ (bound _ (by omega)) (next j)) hr hi (Nat.le_succ _))
    ((p.mono fun _ h => hr.test (le_add_self.trans (next (K+1))) _ h).trans hu)
  change p.prob (fun x => (r.test area (!d) (L.sharp b) i).Covers (draw.thin x) ∧
      ¬∃ s ∈ L.book r i (a 0), s ⊆ draw.thin x) ≤ L.error U fresh.rate at he
  rwa [zero] at he

theorem neutral (hr : r.Finer old) (hi : w.place i ∈ area)
    {U : ℝ} (hu : p.prob (fun x => (old.test area (!d) (flat D.step) i).Covers (draw.available x)) ≤ U) :
    p.prob (fun x => (r.test area (!d) (flat D.max) i).Covers (draw.thin x)) ≤
      L.error U fresh.rate + pins.mass (L.band r i) := by
  have hb := (L.range_depth i).2
  have h := L.extract draw hr hi hb hu
  apply le_trans _ ((p.either _ _).trans (add_le_add h (pins.family (L.band r i))))
  apply p.mono
  intro x hc
  by_cases hh : ∃ s ∈ L.band r i, s ⊆ draw.thin x
  · obtain ⟨s,hs,hh⟩ := hh
    exact .inr ⟨s,hs,hh.trans (draw.pinned x)⟩
  · exact .inl ⟨Round.test_mono _ _ _ _ (fun j => Nat.add_le_add_right (hb j) _) _ hc,hh⟩

theorem same_site (hr : r.Finer old) (hs : s ∈ L.book r i (flat D.limit))
    (hn : ¬r.Straddles d s area i) (ho : r.On area d i j) {x : Ω}
    (hx : s ⊆ draw.thin x) (hj : j ∈ draw.thin x) : w.place j ∈ s.image w.place := by
  obtain ⟨path,b,ht,hb,hmiss⟩ := Round.missed_ray ho.info.2.2.1 hn
  have small : b ≤ flat 1 := le_self_add.trans (hb.le.trans (w.ahead_one d i))
  have cost : b + flat D.step ≤ flat D.limit := by
    intro k
    have := small k
    have := D.order
    simp only [Depths.near,flat,Pi.add_apply] at *; omega
  have hc := hr.test le_rfl _ (ht.carry hmiss (L.mem.mp hs).2.1 cost)
  obtain ⟨y,hy⟩ := draw.old x
  have pass : draw.thin x ⊆ gate.pass y := Finset.inter_subset_left.trans hy
  obtain ⟨l,hl,hh⟩ := L.available y j ho.info.2.1 (gate.screen _ _ (pass hj))
  obtain ⟨g,hg,hm⟩ := hc l hl
  exact Finset.mem_image.mpr ⟨g,hm,hh g hg (pass (hx hm))⟩

theorem joint_hit (hr : r.Finer old) (hi : w.place i ∈ area) {err U : ℝ}
    (he : pins.mass ((L.book r i (flat D.limit)).filter (fun s => r.Straddles d s area i)) ≤ err)
    (hu : p.prob (fun x => (old.test area (!d) (flat D.step) i).Covers (draw.available x)) ≤ U) :
    p.prob (fun x => (r.test area (!d) (L.depth i) i).Covers (draw.thin x) ∧
      r.Straddles d (draw.thin x) area i) ≤ L.error U fresh.rate + err + K*pins.rate*M := by
  let B := L.book r i (flat D.limit)
  let C := B.filter fun s => r.Straddles d s area i
  let E := fun s x => s ⊆ draw.thin x ∧ r.Straddles d (draw.thin x) area i ∧ ¬r.Straddles d s area i
  have each : ∀ s ∈ B, p.prob (E s) ≤ K*pins.rate*pins.weight s := by
    intro s hs
    let t := Finset.univ.filter fun j => r.On area d i j ∧ w.place j ∈ s.image w.place ∧ j ∉ s
    have dis : Disjoint t s := Finset.disjoint_left.mpr fun _ h => (Finset.mem_filter.mp h).2.2.2
    have card : t.card ≤ K := by
      have eq : (t.image w.place).card = t.card := Finset.card_image_iff.mpr (by
        intro u hu v hv he
        exact (Finset.mem_filter.mp hu).2.1.unique (Finset.mem_filter.mp hv).2.1 he)
      have sub : t.image w.place ⊆ s.image w.place := by
        rintro _ hz
        obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hz
        exact (Finset.mem_filter.mp hg).2.2.1
      rw [← eq]; exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (L.mem.mp hs).1)
    apply le_trans _ ((pins.extra_hit s t dis).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) pins.pos.le) (pins.positive s).le))
    apply p.mono
    rintro x ⟨hx,⟨j,hj,ho⟩,hn⟩
    exact ⟨hx.trans (draw.pinned x),j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho,
      L.same_site draw hr hs hn ho hx hj,fun h => hn ⟨j,h,ho⟩⟩,draw.pinned x hj⟩
  have hsum : p.prob (fun x => ∃ s ∈ B, E s x) ≤ K*pins.rate*M := by
    apply ((p.union_finset B E).trans (Finset.sum_le_sum each)).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (L.bound hr hi (fun _ => base)).mass (mul_nonneg (by positivity) pins.pos.le)
  have hex := L.extract draw hr hi (b := flat D.limit) (fun _ => D.order.2.2.2.1.trans (Nat.le_succ _)) hu
  have hh := (p.either _ _).trans (add_le_add hex ((pins.family C).trans he))
  apply le_trans _ ((p.either _ _).trans (add_le_add hh hsum))
  apply p.mono
  rintro x ⟨hc,ho⟩
  by_cases hs : ∃ s ∈ B, s ⊆ draw.thin x
  swap
  · exact .inl (.inl ⟨Round.test_mono _ _ _ _ (L.range_depth i).1 _ hc,hs⟩)
  obtain ⟨s,hs,hx⟩ := hs
  by_cases hn : r.Straddles d s area i
  · exact .inl (.inr ⟨s,Finset.mem_filter.mpr ⟨hs,hn⟩,hx.trans (draw.pinned x)⟩)
  · exact .inr ⟨s,hs,hx,ho,hn⟩

end Board.Ledger
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Direction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board

variable {I Ω : Type} [Fintype Ω] {p : Law Ω} {pins : Pins p I} {n K : ℕ} {w : Board I n}
  {q r : w.Round} {area : Set ℕ} {d : Bool} {P : I → Prop} {i : I} {a : Ω → Finset I}

namespace Round

def Cover (q : w.Round) (area : Set ℕ) (d : Bool) (R : ℕ) (a : Ω → Finset I) (i : I) (x : Ω) :=
  (q.test area d (flat R) i).Covers (a x)

theorem Links.start (link : q.Links d P) (dir : Bool) (hi : w.place i ∈ area) :
    [] ∈ q.test area dir (flat 1) i ∨ ∃ y l, P y ∧ w.Shore d y ∧ w.place y ∈ area ∧
      q.Trip area i y (flat 2) l ∧ l.toFinset.card ≤ 2 := by
  obtain ⟨l,hl,hh⟩ := q.spine hi dir
  cases l with
  | nil => exact .inl hl
  | cons g rest =>
    right
    have ho := hh g (by simp)
    obtain ⟨j,_,ht⟩ := hl
    change q.Trip area i j (flat 1) ([] ++ g :: rest) at ht
    by_cases he : dir = d
    · subst dir
      obtain ⟨u,_,_,hm,he⟩ := ho
      have hg : P g := he ▸ link.east _ hm
      have ho := hh g (by simp)
      exact ⟨g,[g],hg,ho.info.1,ho.info.2.1,ht.redirect.more (fun _ => by norm_num [flat]),by simp⟩
    · have he' : dir = !d := by cases dir <;> cases d <;> simp_all
      obtain ⟨y,l,hy,hs,hp,ht,hl⟩ := link.divert ht (he' ▸ ho.info.1)
      refine ⟨y,l,hy,hs,hp.symm ▸ ho.info.2.1,ht,?_⟩
      have sub : l.toFinset ⊆ {g,y} := by
        intro k hk; simpa using hl (List.mem_toFinset.mp hk)
      exact (Finset.card_le_card sub).trans ((Finset.card_insert_le ..).trans (by simp))

theorem Links.reduce (link : q.Links d P) (dir : Bool) (hi : w.place i ∈ area)
    (pin : ∀ x, a x ⊆ pins.success x) {R : ℕ} {B : ℝ} (hn : 0 ≤ B)
    (bound : ∀ y, P y → w.Shore d y → w.place y ∈ area → p.prob (q.Cover area dir R a y) ≤ B) :
    p.prob (q.Cover area dir (2+R) a i) ≤ 2*pins.rate + B := by
  rcases link.start dir hi with he | ⟨y,l,hy,hs,hp,ht,hk⟩
  · have hh : ∀ x, ¬q.Cover area dir (2+R) a i x := by
      intro x hc
      have h := test_mono _ _ _ _ (show flat 1 ≤ flat (2+R) from fun _ => by simp only [flat]; omega) _ hc _ he
      simp [Trial.Hit] at h
    simp only [Law.prob,hh,↓reduceIte,Finset.sum_const_zero] <;> linarith [pins.pos]
  have hhit : p.prob (fun x => Trial.Hit (a x) l) ≤ 2*pins.rate := by
    have hb := pins.extra_hit ∅ l.toFinset (Finset.disjoint_empty_right _)
    simp only [Finset.empty_subset,true_and,Pins.weight,Finset.card_empty,pow_zero,mul_one] at hb
    exact ((p.mono fun x ⟨g,hg,hm⟩ => ⟨g,List.mem_toFinset.mpr hg,pin x hm⟩).trans hb).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) pins.pos.le)
  apply le_trans _ ((p.either _ _).trans (add_le_add hhit (bound y hy hs hp)))
  apply p.mono
  intro x hc
  by_cases h : Trial.Hit (a x) l
  · exact .inl h
  · exact .inr (ht.carry h hc le_rfl)

theorem Finer.escape (hr : q.Finer r) {R F : ℕ} {b : Budget} (hb : b ≤ flat F)
    {s t u : Finset I} (hsub : u ⊆ s) (hc : (q.test area d (flat (F+R)) i).Covers u)
    (hmiss : ¬(r.test area (!d) b i).Covers s) (ht : (r.test area (!d) b i).Covers t) :
    ∃ g ∈ t, (q.test area d (flat R) g).Covers u := by
  obtain ⟨l,hl,hn⟩ := Trial.missed hmiss
  obtain ⟨pre,g,rest,rfl,_,hg⟩ := (ht _ hl).first
  obtain ⟨_,_,hpath⟩ := hl
  obtain ⟨l,hl,h⟩ := hr.trip (hpath.redirect.more hb)
  refine ⟨g,hg,hl.carry ?_ hc le_rfl⟩
  rintro ⟨j,hj,hm⟩
  have hh := h hj
  exact hn ⟨j,by simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at *; tauto,hsub hm⟩

end Round

namespace Ledger

variable [Fintype I] {gamma alpha : ℝ} {gate : Trial.Gates pins w.place K gamma alpha}
  {old : w.Round} {D : Depths K} {M A : ℝ} (L : Ledger gate old area d D M A)
  {fresh : Pins p I} (draw : gate.Draw fresh)

structure Switched (r q : w.Round) (P : I → Prop) (a : Ω → Finset I) (b err v U : ℝ) : Prop where
  mid : r.Finer old
  last : q.Finer r
  link : q.Links d P
  thinned : ∀ x, a x ⊆ draw.thin x
  crude : ∀ i, w.place i ∈ area → p.prob (old.Cover area (!d) D.step draw.available i) ≤ U
  rare : ∀ i, w.place i ∈ area → w.Shore d i →
    pins.mass ((L.book r i (flat D.limit)).filter (fun s => r.Straddles d s area i)) ≤ err
  large : ∀ i, w.place i ∈ area → P i → b ≤ pins.mass (L.band r i)
  positive : 0 < b
  small : err+L.loss ≤ b/4
  pairs : 12*L.beta < b^2
  nonneg : 0 ≤ v
  shared : ∀ B, b/4 ≤ pins.mass B → ∃ event : Ω → Prop, p.prob event ≤ v ∧
    (∀ g, w.place g ∈ area → P g → B ⊆ L.band r g → ∀ x, g ∈ a x → event x) ∧
    ∀ j, (∀ s ∈ B, s.Nonempty ∧ ∀ g ∈ s, w.rank j < w.rank g) →
      ∀ R, p.Independent event (q.Cover area d R a j)

namespace Switched

variable {L draw} {b err v U : ℝ} (h : L.Switched draw r q P a b err v U)

include h in
theorem at_key (hi : w.place i ∈ area) (he : w.Shore d i) (hp : P i)
    {R : ℕ} {S : ℝ} (hS : 0 ≤ S) (bound : ∀ j, w.place j ∈ area → p.prob (q.Cover area d R a j) ≤ S) :
    p.prob (q.Cover area d (D.max+R) a i) ≤ L.error U fresh.rate + err + K*pins.rate*M + K*v*S := by
  have rare := h.rare i hi he
  obtain ⟨t,ht,B,hB,hall,hrank⟩ := L.barriers h.mid hi rare (h.large i hi hp) h.positive h.small h.pairs
  obtain ⟨e,he,pass,indep⟩ := h.shared B hB
  have hc := L.cut hi base (L.band_sub ht)
  have inside : ∀ j ∈ t, w.place j ∈ area := fun _ hj =>
    Round.keys_inside ((L.core r hi base).refines _ hc.1) hc.2 hj
  have each : ∀ j ∈ t, p.prob (fun x => e x ∧ q.Cover area d R a j x) ≤ v*S := by
    intro j hj
    rw [indep j (fun s hs => ⟨(hrank _ hs).1,fun g hg => (hrank _ hs).2 g hg j hj⟩) R]
    exact mul_le_mul he (bound _ (inside _ hj)) (p.positive _) h.nonneg
  have high : p.prob (fun x => ∃ j ∈ t, e x ∧ q.Cover area d R a j x) ≤ K*v*S := by
    apply ((p.union_finset t _).trans (Finset.sum_le_sum each)).trans
    rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (L.mem.mp ht).1) (mul_nonneg h.nonneg hS)
  have low := L.joint_hit draw h.mid hi rare (h.crude _ hi)
  apply le_trans _ ((p.either _ _).trans (add_le_add low high))
  apply p.mono
  intro x hx
  have hD := D.order
  obtain ⟨g,hg,ho⟩ := Round.hits hi (show flat 1 ≤ flat (D.max+R) from fun _ => by simp only [flat]; omega) hx
  by_cases hwest : (r.test area (!d) (L.depth i) i).Covers (draw.thin x)
  · exact .inl ⟨hwest,g,h.thinned x hg,h.last.on ho⟩
  have hd : L.depth i ≤ flat D.max := (L.range_depth _).2.trans (fun _ => hD.2.2.2.2)
  obtain ⟨j,hj,hcov⟩ := h.last.escape hd (h.thinned x) hx hwest (L.mem.mp ht).2.1
  have pg : P g := by obtain ⟨u,_,_,hm,rfl⟩ := ho; exact h.link.east u hm
  exact .inr ⟨j,hj,pass g ho.info.2.1 pg (hall g ho.info.2.1 ho.info.2.2.1) x hg,hcov⟩

include h in
theorem iterate {t : ℝ} (ht : 0 ≤ t) (herr : 0 ≤ err) (hU : 0 ≤ U)
    (he : 2*pins.rate + L.error U fresh.rate + err + K*pins.rate*M ≤ t/4)
    (hv : K*v ≤ 1/2) (j : ℕ) (hi : w.place i ∈ area) :
    p.prob (q.Cover area d (j*(2+D.max)) a i) ≤ t/2 + (K*v)^j := by
  have vpos := h.nonneg
  induction j generalizing i with
  | zero =>
    rw [pow_zero]
    linarith [p.positive (fun x => ¬q.Cover area d (0*(2+D.max)) a i x),
      p.neg (q.Cover area d (0*(2+D.max)) a i)]
  | succ j ih =>
    let S := t/2+(K*v)^j
    have hS : 0 ≤ S := by unfold S; positivity
    have hpos : 0 ≤ L.error U fresh.rate + err + K*pins.rate*M + K*v*S := by
      have := fresh.pos
      have := pins.pos
      have := L.positive.1
      have := L.mass
      unfold error; positivity
    have hb := h.link.reduce d hi (fun x => (h.thinned x).trans (draw.pinned x)) hpos
      (fun _ hp he hi => h.at_key hi he hp hS (fun _ hi => ih hi))
    rw [Nat.succ_mul,add_comm (j*_ ),add_assoc,pow_succ']
    apply hb.trans
    unfold S
    linarith only [he,mul_le_mul_of_nonneg_right hv ht]

end Switched
end Ledger
end OAI.Geometry.Hirsch.Layer.Board
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Cluster
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer

namespace Coins

variable {Bit I : Type} [Fintype Bit] [DecidableEq Bit] [Fintype I] (coin : Coins Bit)

theorem selected {S : Set Bit} {pick : Table Bit → Option I} (hp : Table.Reads S pick)
    (ev : I → Table Bit → Prop) {U : ℝ} (hu : 0 ≤ U)
    (hh : ∀ i, Table.Reads Sᶜ (ev i) ∧ coin.law.prob (ev i) ≤ U) :
    coin.law.prob (fun x => ∃ i, pick x = some i ∧ ev i x) ≤ U := by
  let chosen := fun i x => pick x = some i
  have mass : ∑ i, coin.law.prob (chosen i) ≤ 1 := by
    have hm := coin.law.multiplicity Finset.univ chosen (fun _ => True) (M := 1) (by
      intro x
      apply Finset.card_le_one.mpr
      intro i hi j hj
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi hj
      exact Option.some.inj (hi.symm.trans hj)) (by simp)
    simpa [coin.law.certain (fun _ => True.intro)] using hm
  calc
    _ ≤ ∑ i, coin.law.prob (fun x => chosen i x ∧ ev i x) := coin.law.union _
    _ ≤ ∑ i, coin.law.prob (chosen i)*U := by
      apply Finset.sum_le_sum
      intro i _
      have h : Table.Reads Sᶜᶜ (chosen i) := by
        rw [compl_compl]
        exact fun x y hx => congrArg (· = some i) (hp x y hx)
      rw [coin.independent h (hh i).1]
      exact mul_le_mul_of_nonneg_left (hh i).2 (coin.law.positive _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hu mass

end Coins

namespace Board.Round

variable {I : Type} {n : ℕ} {w : Board I n} {r : w.Round} {d : Bool} {area A B : Set ℕ}
  {i j : I} {b : Budget} {l : List I}

def portion (area : Set ℕ) (b : Budget) : Budget := fun x => if x/3 ∈ area then b x else 0

theorem Trip.portion (ht : r.Trip area i j b l) : r.Trip area i j (portion area b) l := by
  induction ht with
  | nil => exact .nil
  | @go i j k d b a path hi hm ha ht ih =>
    refine .go hi hm ?_ ih
    intro x
    by_cases hx : x/3 ∈ area
    · simpa [Round.portion,hx] using ha x
    · have hh : x ≠ w.layer i := fun e => hx (e.symm ▸ hi)
      simp [Round.portion,hx,atLayer,hh]

theorem Trip.join {k : I} {path : List I} (ht : r.Trip A i j b l) (hu : r.Trip B j k b path)
    (hd : Disjoint A B) : r.Trip (A ∪ B) i k b (l ++ path) := by
  apply ((ht.portion.widen Set.subset_union_left).append (hu.portion.widen Set.subset_union_right)).more
  intro x
  by_cases hx : x/3 ∈ A
  · have := Set.disjoint_left.mp hd hx; simp [Round.portion,hx,this]
  · simp only [Pi.add_apply,Round.portion,ite_eq_right hx,zero_add]; split <;> omega

theorem Trip.exits (ht : r.Trip area i j b l) (hi : w.place i ∈ area)
    (hj : w.place j ∉ area) (hs : w.Shore (!d) j) :
    ∃ x ∈ area, if d then x+1 = w.place j else w.place j+1 = x := by
  induction ht with
  | nil => contradiction
  | @go i j k e b a path h hm ha ht ih =>
    by_cases hh : w.place j ∈ area
    · exact ih hh hj hs
    have he : j = k := by cases ht <;> simp_all
    subst k
    rcases hm with ⟨hl,rfl | jump⟩
    · have h₁ := w.east i hl
      have h₂ := w.west i hl
      have ne : w.place (w.step i e) ≠ w.place i := fun he => hj (he.symm ▸ hi)
      refine ⟨w.place i,hi,?_⟩
      cases d <;> cases e <;> simp [place,Shore] at hs ne ⊢ <;> omega
    · exact (hh ((show w.place j = w.place i from congrArg (· / 3) (r.localJump _ _ _ jump).2.1).symm ▸ hi)).elim

def Precedes (d : Bool) (A B : Set ℕ) := ∀ x ∈ A, ∀ y ∈ B, if d then x < y else y < x

theorem Precedes.disjoint (h : Precedes d A B) : Disjoint A B :=
  Set.disjoint_left.mpr fun x hx hy => by have := h x hx x hy; split at this <;> omega

theorem Precedes.ends (h : Precedes d A B) (hi : w.place i ∈ B)
    (ht : r.Trip B i j b l) (he : Ends w B d j) : Ends w (A ∪ B) d j := by
  rcases he with ⟨hj,hn⟩ | ⟨hj,hs⟩
  · exact .inl ⟨.inr hj,hn⟩
  obtain ⟨x,hx,he⟩ := ht.exits hi hj hs
  have hn : w.place j ∉ A := by
    intro hh
    have := h _ hh x hx
    cases d <;> simp_all <;> omega
  exact .inr ⟨fun hh => hh.elim hn hj,hs⟩

def restrict (w : Board I n) (area : Set ℕ) (s : Finset I) := s.filter fun g => w.place g ∈ area

theorem Trip.hit (ht : r.Trip area i j b l) (s : Finset I) :
    Trial.Hit (restrict w area s) l ↔ Trial.Hit s l :=
  ⟨fun h => h.mono (Finset.filter_subset ..),fun ⟨g,hg,hm⟩ => ⟨g,hg,Finset.mem_filter.mpr ⟨hm,(ht.member hg).1⟩⟩⟩

variable {Bit : Type} [Fintype Bit] [DecidableEq Bit] [Fintype I] {coin : Coins Bit}
  {a : Table Bit → Finset I} {R : ℕ}

omit [Fintype Bit] [DecidableEq Bit] [Fintype I] in
theorem reads_cover {S : Set Bit}
    (read : ∀ g, w.place g ∈ area → w.rank g < w.rank i → Table.Reads S (fun x => g ∈ a x)) :
    Table.Reads S (r.Cover area d R a i) := by
  intro x y h
  have eq : ∀ l ∈ r.test area d (flat R) i, Trial.Hit (a x) l ↔ Trial.Hit (a y) l := by
    rintro l ⟨j,_,ht⟩
    have same := fun g hg => read g (ht.member hg).1 (ht.member hg).2 x y h
    exact ⟨fun ⟨g,hg,hm⟩ => ⟨g,hg,(same g hg).mp hm⟩,fun ⟨g,hg,hm⟩ => ⟨g,hg,(same g hg).mpr hm⟩⟩
  exact propext ⟨fun hc l hl => (eq l hl).mp (hc l hl),fun hc l hl => (eq l hl).mpr (hc l hl)⟩

structure Cap (coin : Coins Bit) (r : w.Round) (d : Bool) (R : ℕ) (a : Table Bit → Finset I)
    (area : Set ℕ) (S : Set Bit) (U : ℝ) : Prop where
  nonneg : 0 ≤ U
  reads : ∀ i, w.place i ∈ area → Table.Reads S (fun x => i ∈ a x)
  bound : ∀ i, w.place i ∈ area → coin.law.prob (r.Cover area d R a i) ≤ U

theorem Cap.join {S T : Set Bit} {U V : ℝ} (ha : Cap coin r d R a A S U) (hb : Cap coin r d R a B T V)
    (h : Precedes d A B) (hd : Disjoint S T) : Cap coin r d R a (A ∪ B) (S ∪ T) (U+V) := by
  refine ⟨add_nonneg ha.nonneg hb.nonneg,fun i hi => hi.elim (fun h => (ha.reads i h).mono Set.subset_union_left)
    (fun h => (hb.reads i h).mono Set.subset_union_right),?_⟩
  intro i hi
  rcases hi with hi | hi
  swap
  · apply le_trans _ ((hb.bound i hi).trans (le_add_of_nonneg_left ha.nonneg))
    apply coin.law.mono
    rintro x hc l ⟨j,he,ht⟩
    exact hc _ ⟨j,h.ends hi ht he,ht.widen Set.subset_union_right⟩
  let missed := fun s j => ∃ l, Ends w A d j ∧ r.Trip A i j (flat R) l ∧ ¬Trial.Hit s l
  let pick := fun s => if hh : ∃ j, missed s j then some hh.choose else none
  let sel := fun x => pick (restrict w A (a x))
  have reads : Table.Reads S sel := by
    intro x y he
    apply congrArg pick
    ext g
    by_cases hg : w.place g ∈ A
    · simpa [restrict,hg] using iff_of_eq (ha.reads g hg x y he)
    · simp [restrict,hg]
  let ev := fun j x => w.place j ∈ B ∧ r.Cover B d R a j x
  have hh := coin.selected reads ev hb.nonneg (by
    intro j
    constructor
    · have hr : Table.Reads T (r.Cover B d R a j) := reads_cover (fun g hg _ => hb.reads g hg)
      exact fun x y he => congrArg (And (w.place j ∈ B)) (hr x y (he.mono (fun _ ht hs => Set.disjoint_left.mp hd hs ht)))
    · by_cases hj : w.place j ∈ B
      · exact (coin.law.mono fun _ hh => hh.2).trans (hb.bound j hj)
      · simpa [ev,hj,Law.prob] using hb.nonneg)
  apply le_trans _ ((coin.law.either _ _).trans (add_le_add (ha.bound i hi) hh))
  apply coin.law.mono
  intro x hc
  by_cases hc' : r.Cover A d R a i x
  · exact .inl hc'
  right
  have ex : ∃ j, missed (restrict w A (a x)) j := by
    obtain ⟨l,⟨j,he,ht⟩,hm⟩ := Trial.missed hc'
    exact ⟨j,l,he,ht,fun h => hm ((ht.hit _).mp h)⟩
  obtain ⟨l,he,ht,hm⟩ := ex.choose_spec
  have hn : ¬Trial.Hit (a x) l := fun hh => hm ((ht.hit _).mpr hh)
  have hj : w.place ex.choose ∈ B := by
    by_contra h'
    apply hn (hc _ ⟨_,?_,ht.widen Set.subset_union_left⟩)
    exact he.imp (fun h => ⟨.inl h.1,h.2⟩) (fun h => ⟨fun hh => hh.elim h.1 h',h.2⟩)
  refine ⟨ex.choose,by simp [sel,pick,ex],hj,?_⟩
  rintro l' ⟨k,hk,hu⟩
  obtain ⟨g,hg,hga⟩ := hc _ ⟨k,h.ends hj hu hk,ht.join hu h.disjoint⟩
  exact ⟨g,(List.mem_append.mp hg).resolve_left (fun h => hn ⟨g,h,hga⟩),hga⟩

end Board.Round
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Merge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board

def piece (width j : ℕ) : Set ℕ := {x | x/width = j}

def pieces (width j a : ℕ) : Set ℕ := {x | j ≤ x/width ∧ x/width < j+a}

theorem pieces_succ (width j a : ℕ) :
    pieces width j (a+1) = pieces width j a ∪ piece width (j+a) := by
  ext x; simp only [pieces,piece,Set.mem_ofPred_eq,Set.mem_union]; omega

theorem pieces_eq (width j a : ℕ) (ha : 0 < a) :
    pieces width (j*a) a = piece (width*a) j := by
  ext x
  simp only [pieces,piece,Set.mem_ofPred_eq,← Nat.div_div_eq_div_mul]
  rw [show j*a+a = (j+1)*a by ring,← Nat.le_div_iff_mul_le ha,← Nat.div_lt_iff_lt_mul ha]
  omega

variable {I Bit : Type} {n : ℕ} (w : Board I n) (keys : Bit → Finset I)

def home (width : ℕ) (i : I) := piece width (w.place i / width)

theorem home_eq {width j : ℕ} {i : I} (h : w.place i ∈ piece width j) : w.home width i = piece width j :=
  congrArg (piece width) h

theorem home_sub (width a : ℕ) (i : I) : w.home width i ⊆ w.home (width*a) i := by
  intro x hx
  change x/width = w.place i/width at hx
  change x/(width*a) = w.place i/(width*a)
  simp only [← Nat.div_div_eq_div_mul,hx]

def zone (area : Set ℕ) : Set Bit :=
  {b | (keys b).Nonempty ∧ ∀ g ∈ keys b, w.place g ∈ area}

theorem zone_mono {area region : Set ℕ} (h : area ⊆ region) : w.zone keys area ⊆ w.zone keys region :=
  fun _ hb => ⟨hb.1,fun _ hg => h (hb.2 _ hg)⟩

theorem zone_disjoint {A B : Set ℕ} (hd : Disjoint A B) : Disjoint (w.zone keys A) (w.zone keys B) := by
  apply Set.disjoint_left.mpr
  rintro b ⟨⟨g,hg⟩,hA⟩ ⟨_,hB⟩
  exact Set.disjoint_left.mp hd (hA _ hg) (hB _ hg)

namespace Round

variable {w keys} [Fintype Bit] [DecidableEq Bit] [Fintype I] {coin : Coins Bit}
  {r : w.Round} {d : Bool} {R : ℕ} {select : Table Bit → Finset I} {U : ℝ}

def Caps (coin : Coins Bit) (keys : Bit → Finset I) (r : w.Round) (d : Bool) (R : ℕ)
    (select : Table Bit → Finset I) (width : ℕ) (U : ℝ) :=
  ∀ j, Cap coin r d R select (piece width j) (w.zone keys (piece width j)) U

theorem Caps.merge {width a : ℕ} (h : Caps coin keys r d R select width U) (ha : 0 < a) :
    Caps coin keys r d R select (width*a) (a*U) := by
  have aux : ∀ j k, Cap coin r d R select (pieces width j k) (w.zone keys (pieces width j k)) ((k : ℝ)*U) := by
    intro j k
    induction k with
    | zero =>
      have he : pieces width j 0 = ∅ := by ext; simp [pieces]
      rw [he,Nat.cast_zero,zero_mul]; exact ⟨le_rfl,by simp,by simp⟩
    | succ k ih =>
      rw [pieces_succ,Nat.cast_succ,add_mul,one_mul]
      let A := pieces width j k
      let B := piece width (j+k)
      have ord : Precedes true A B := by
        intro x hx y hy
        have lt : x/width < y/width := hx.2.trans_eq hy.symm
        exact lt_of_not_ge fun hh => lt.not_ge (Nat.div_le_div_right hh)
      have dis := w.zone_disjoint keys ord.disjoint
      have hh : Cap coin r d R select (A ∪ B) (w.zone keys A ∪ w.zone keys B) (k*U+U) := by
        cases d
        · rw [Set.union_comm A,Set.union_comm (w.zone keys A),add_comm]
          exact (h _).join ih (fun x hx y hy => ord y hy x hx) dis.symm
        · exact ih.join (h _) ord dis
      exact ⟨hh.nonneg,fun i hi => (hh.reads i hi).mono (Set.union_subset
        (w.zone_mono keys Set.subset_union_left) (w.zone_mono keys Set.subset_union_right)),hh.bound⟩
  intro j; rw [← pieces_eq width j a ha]; exact aux _ _

end Round
end OAI.Geometry.Hirsch.Layer.Board
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Visibility
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer

variable {I Bit : Type} [Fintype Bit] [DecidableEq Bit] [Fintype I] {coin : Coins Bit}
  {raw fresh : coin.Raw I} (rule : Coins.Rules raw)

namespace Coins

omit [Fintype Bit] [Fintype I] in
theorem Raw.force_keep {s : Finset I} {x : Table Bit} {b : Bit} (hb : b ∉ raw.bitsOf s) :
    raw.force s x b = x b := by simp [force,Table.replace,hb]

omit [Fintype Bit] [Fintype I] in
theorem Raw.force_empty (raw : coin.Raw I) (x : Table Bit) : raw.force ∅ x = x := by
  ext; simp [force,bitsOf,Table.replace]

omit [Fintype Bit] [Fintype I] in
theorem Raw.force_reads (raw : coin.Raw I) (s : Finset I) {S : Set Bit} {x y : Table Bit} (h : Set.EqOn x y S) :
    Set.EqOn (raw.force s x) (raw.force s y) S := by
  intro b hb
  simp only [force,Table.replace,h hb]

theorem Raw.force_pin (raw : coin.Raw I) {s : Finset I} {i : I} (hi : i ∉ s) (x : Table Bit) :
    i ∈ raw.pins.success (raw.force s x) ↔ i ∈ raw.pins.success x := by
  simp only [mem]
  apply iff_of_eq
  apply reads_all
  intro b hb
  apply force_keep
  rintro h
  obtain ⟨j,hj,hb'⟩ := Finset.mem_biUnion.mp h
  exact Finset.disjoint_left.mp (raw.unique i j (fun he => hi (he.symm ▸ hj))) hb hb'

def Rules.watch (hide s : Finset I) (x : Table Bit) := rule.pass (raw.force s x) \ hide

theorem Rules.watch_pin {hide s : Finset I} (hs : s ⊆ hide) (x : Table Bit) :
    rule.watch hide s x ⊆ raw.pins.success x := by
  intro g hg
  obtain ⟨hg,hn⟩ := Finset.mem_sdiff.mp hg
  exact (raw.force_pin (fun h => hn (hs h)) x).mp ((rule.mem ..).mp hg).1

end Coins

structure Stamp (Bit I : Type) where
  age : Bit → ℕ
  keys : Bit → Finset I
  pin : Bit → Prop

namespace Stamp

variable (tag : Stamp Bit I) {n : ℕ} (w : Board I n) {k width : ℕ}

def scope (k width : ℕ) (i : I) : Set Bit :=
  {b | tag.age b ≤ k ∧ b ∈ w.zone tag.keys (w.home width i) ∧ ∀ j ∈ tag.keys b, w.rank j ≤ w.rank i}

omit [Fintype Bit] [DecidableEq Bit] [Fintype I] in
theorem scope_mono {i j : I} {k' width' : ℕ} (hk : k ≤ k') (hh : w.home width i ⊆ w.home width' j)
    (hr : w.rank i ≤ w.rank j) : tag.scope w k width i ⊆ tag.scope w k' width' j :=
  fun _ h => ⟨h.1.trans hk,w.zone_mono _ hh h.2.1,fun g hg => (h.2.2 g hg).trans hr⟩

def Tagged (raw : coin.Raw I) (k : ℕ) :=
  ∀ i b, b ∈ raw.bits i → tag.pin b ∧ tag.age b ≤ k ∧ tag.keys b = {i}

structure Visible (rule : Coins.Rules raw) (k width : ℕ) : Prop where
  pins : tag.Tagged raw k
  bars : ∀ i b, b ∈ rule.barriers i → ¬tag.pin b ∧ b ∈ tag.scope w k width i
  ok : ∀ i, Table.Reads (tag.scope w k width i) (rule.ok i)

variable {tag w rule}

omit [Fintype Bit] [DecidableEq Bit] [Fintype I] in
theorem Tagged.scope (ht : tag.Tagged raw k) (i : I) : ↑(raw.bits i) ⊆ tag.scope w k width i := by
  intro b hb
  obtain ⟨_,hk,he⟩ := ht i b hb
  refine ⟨hk,?_,?_⟩
  · simp [Board.zone,he,Board.home,Board.piece]
  · simp [he]

omit [Fintype Bit] [DecidableEq Bit] [Fintype I] in
theorem Tagged.whole (ht : tag.Tagged raw k) (i : I) :
    ∀ j b, b ∈ raw.bits j → b ∈ tag.scope w k width i → ↑(raw.bits j) ⊆ tag.scope w k width i := by
  intro j b hb hs c hc
  obtain ⟨_,_,he⟩ := ht _ _ hb
  obtain ⟨_,hk,hc⟩ := ht _ _ hc
  exact ⟨hk,by simpa only [Board.zone,Set.mem_ofPred_eq,he,hc] using hs.2⟩

namespace Visible

variable (h : tag.Visible w rule k width)

include h in
theorem pass (i : I) : Table.Reads (tag.scope w k width i) (fun x => i ∈ rule.pass x) := by
  intro x y he
  have hp := (Coins.reads_all (raw.bits i)).mono (h.pins.scope i) x y he
  have hb := (Coins.reads_all (rule.barriers i)).mono (fun b hb => (h.bars i b hb).2) x y he
  simp only [Coins.Rules.mem,Coins.Raw.mem,hp,hb,h.ok i x y he]

include h in
theorem watch (hide s : Finset I) (i : I) : Table.Reads (tag.scope w k width i)
    (fun x => i ∈ rule.watch hide s x) := by
  intro x y he
  simp only [Coins.Rules.watch,Finset.mem_sdiff,h.pass i _ _ (raw.force_reads s he)]

include h in
omit [Fintype Bit] [DecidableEq Bit] [Fintype I] in
theorem enlarge (a : ℕ) : tag.Visible w rule k (width*a) := by
  have sub := fun i => tag.scope_mono w (k := k) le_rfl (w.home_sub width a i) le_rfl
  exact ⟨h.pins,fun i b hb => ⟨(h.bars i b hb).1,sub i (h.bars i b hb).2⟩,
    fun i => (h.ok i).mono (sub i)⟩

include h in
theorem cover (hide s : Finset I) (r : w.Round) (d : Bool) (R : ℕ) (i : I) :
    Table.Reads (tag.scope w k width i) (r.Cover (w.home width i) d R (rule.watch hide s) i) := by
  apply Board.Round.reads_cover
  intro j hj hr
  exact (h.watch hide s j).mono (tag.scope_mono w le_rfl (w.home_eq hj).subset hr.le)

end Visible

def hidden (w : Board I n) (g : I) := Finset.univ.filter fun i => w.place i = w.place g

def bad (rule : Coins.Rules raw) (r : w.Round) (d : Bool) (width R : ℕ) (g : I) :=
  r.Cover (w.home width g) d R (rule.watch (hidden w g) ∅) g

def Capped (tag : Stamp Bit I) (rule : Coins.Rules raw) (r : w.Round) (d : Bool) (width R : ℕ) (t : ℝ) :=
  ∀ hide s, s ⊆ hide → Board.Round.Caps coin tag.keys r d R (rule.watch hide s) width t

variable {r : w.Round} {d : Bool} {R K : ℕ} {t : ℝ}

theorem Visible.capped (h : tag.Visible w rule k width) (ht : 0 ≤ t)
    (hh : ∀ hide s, s ⊆ hide → ∀ i, coin.law.prob (r.Cover (w.home width i) d R (rule.watch hide s) i) ≤ t) :
    tag.Capped rule r d width R t := by
  intro hide s hs j
  refine ⟨ht,fun i hi => (h.watch hide s i).mono ?_,fun i hi => ?_⟩
  · rw [← w.home_eq hi]; exact fun _ hb => hb.2.1
  · rw [← w.home_eq hi]; exact hh hide s hs i

theorem Capped.merge (h : tag.Capped rule r d width R t) {a : ℕ} (ha : 0 < a) :
    tag.Capped rule r d (width*a) R (a*t) := fun hide s hs => (h hide s hs).merge ha

theorem Capped.given (h : tag.Capped rule r d width R t) (g : I) (s : Finset I)
    (hs : ∀ i ∈ s, w.place i = w.place g) : raw.pins.given (bad rule r d width R g) s ≤ t := by
  rw [← raw.forced]
  have sub : s ⊆ hidden w g := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs i hi⟩
  have hh := (h _ s sub (w.place g / width)).bound g rfl
  simp only [bad,Board.Round.Cover,Coins.Rules.watch,Coins.Raw.force_empty]
  exact hh

theorem Visible.screen (h : tag.Visible w rule k width) (thr : Thresholds K) :
    tag.Visible w (rule.screen thr (bad rule r d width R)) k width := by
  refine ⟨h.pins,h.bars,fun i => ?_⟩
  have he := h.cover (hidden w i) ∅ r d R i
  exact fun x y hh => congrArg₂ And (h.ok i x y hh) (raw.reads_screen he (h.pins.whole i) thr x y hh)

theorem available (rule : Coins.Rules raw) (thr : Thresholds K) {x : Table Bit} {g : I}
    (hn : ¬bad rule r d width R g x) :
    ∃ l ∈ r.test (w.home width g) d (Board.flat R) g,
      ∀ j ∈ l, j ∈ (rule.screen thr (bad rule r d width R)).pass x → w.place j = w.place g := by
  obtain ⟨l,hl,hm⟩ := Trial.missed hn
  refine ⟨l,hl,fun j hj hh => ?_⟩
  by_contra he
  apply hm
  refine ⟨j,hj,?_⟩
  simpa [Coins.Rules.watch,Coins.Raw.force_empty,hidden,he] using rule.screen_pass thr _ x hh

end Stamp
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Fresh
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Stamp

open Coins

variable {I Bit : Type} [Fintype Bit] [DecidableEq Bit] [Fintype I] {coin : Coins Bit}
  {raw fresh : coin.Raw I} {rule : Rules raw} {n : ℕ} {w : Board I n} {k width : ℕ}
  {tag : Stamp Bit I}

structure Fresh (tag : Stamp Bit I) (fresh : coin.Raw I) (k : ℕ) : Prop where
  tagged : tag.Tagged fresh (k+1)
  age : ∀ i b, b ∈ fresh.bits i → tag.age b = k+1

namespace Fresh

variable (h : tag.Fresh fresh k) (hr : tag.Visible w rule k width)

include h hr in
omit [Fintype Bit] [DecidableEq Bit] [Fintype I] in
theorem separate : raw.Separate fresh := by
  intro i j
  apply Finset.disjoint_left.mpr
  intro b hb hb'
  have := (hr.pins _ _ hb).2.1
  have := h.age _ _ hb'
  omega

include h in
omit [Fintype Bit] in
theorem previous (i : I) : tag.scope w k width i ⊆ (↑(fresh.bitsOf Finset.univ))ᶜ := by
  intro b hb hh
  obtain ⟨j,_,hb'⟩ := Finset.mem_biUnion.mp hh
  have := hb.1
  have := h.age _ _ hb'
  omega

include h hr in
omit [Fintype Bit] [Fintype I] in
theorem combined : tag.Tagged (raw.join fresh (h.separate hr)) (k+1) := by
  intro i b hb
  rcases Finset.mem_union.mp hb with hb | hb
  · obtain ⟨hp,ha,hk⟩ := hr.pins i b hb
    exact ⟨hp,ha.trans (Nat.le_succ _),hk⟩
  · exact h.tagged i b hb

variable {K : ℕ} {gamma alpha : ℝ} (gate : Trial.Gates raw.pins w.place K gamma alpha)
  (he : gate.pass = rule.pass) (hide s : Finset I) (hs : s ⊆ hide)

def draw : gate.Draw fresh.pins where
  available := rule.watch hide s
  old x := ⟨raw.force s x,by rw [he]; exact Finset.sdiff_subset⟩
  pin := rule.watch_pin hs
  independent E t := by
    apply coin.independent (s := ↑(fresh.bitsOf Finset.univ))
    · intro x y eq
      apply congrArg E
      ext i
      exact iff_of_eq ((hr.watch hide s i).mono (h.previous i) x y eq)
    · apply (fresh.reads t).mono
      intro b hb
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hb
      exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hj⟩

variable (bars : I → Finset Bit) (hb : ∀ i b, b ∈ bars i → ¬tag.pin b ∧ b ∈ tag.scope w (k+1) width i)

include h hr hb in
omit [Fintype Bit] [Fintype I] in
theorem disjoint (i j : I) : Disjoint (rule.barriers i ∪ bars i) ((raw.join fresh (h.separate hr)).bits j) := by
  apply Finset.disjoint_left.mpr
  intro b hm hp
  rcases Finset.mem_union.mp hm with hm | hm
  · exact (hr.bars i b hm).1 (h.combined hr j b hp).1
  · exact (hb i b hm).1 (h.combined hr j b hp).1

def advance := rule.next (h.separate hr) bars (h.disjoint hr bars hb)

omit [Fintype Bit] [Fintype I] in
theorem visible : tag.Visible w (h.advance hr bars hb) (k+1) width := by
  have sub : ∀ i, tag.scope w k width i ⊆ tag.scope w (k+1) width i :=
    fun _ => tag.scope_mono w (Nat.le_succ k) Set.Subset.rfl le_rfl
  refine ⟨h.combined hr,fun i b hm => ?_,fun i => (hr.ok i).mono (sub i)⟩
  rcases Finset.mem_union.mp hm with hm | hm
  · exact ⟨(hr.bars _ _ hm).1,sub i (hr.bars _ _ hm).2⟩
  · exact hb _ _ hm

theorem reliable {margin loss v : ℝ} (hv : 0 < v) (hv' : v ≤ 1) (hv'' : ∀ i, v ≤ coin.weight (bars i))
    (hrel : rule.Reliable w.place K margin loss) :
    (h.advance hr bars hb).Reliable w.place K (margin*v) loss :=
  rule.reliable_next _ _ _ hrel (fun i => (hr.ok i).mono (h.previous i)) hv hv' hv''

theorem watched (x : Table Bit) (g : I) (hg : g ∈ (h.advance hr bars hb).watch hide s x) :
    g ∈ (h.draw hr gate he hide s hs).thin x ∧ All (bars g) x := by
  let total := raw.join fresh (h.separate hr)
  let y := total.force s x
  obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hg
  obtain ⟨hp,_,hall⟩ := (rule.next_pass _ _ _ y g).mp hm
  have old : g ∈ rule.pass (raw.force s x) := by
    apply (iff_of_eq (hr.pass g y _ ?_)).mp hp
    intro b hscope
    have eq : b ∈ total.bitsOf s ↔ b ∈ raw.bitsOf s := by
      simp only [Raw.bitsOf,Finset.mem_biUnion,total,Raw.join,Finset.mem_union]
      have no : ∀ i, b ∉ fresh.bits i := fun i hi => h.previous g hscope
        (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩)
      simp [no]
    simp only [y,Raw.force,Table.replace,Finset.mem_coe,eq]
  have pinned := (h.advance hr bars hb).watch_pin hs x hg
  rw [Raw.join_success] at pinned
  refine ⟨Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨old,hn⟩,(Finset.mem_inter.mp pinned).2⟩,?_⟩
  intro b hm
  have free : b ∉ total.bitsOf s := by
    rintro hh
    obtain ⟨j,_,hp⟩ := Finset.mem_biUnion.mp hh
    exact (hb _ _ hm).1 (h.combined hr j b hp).1
  exact (Raw.force_keep free).symm.trans (hall _ hm)

end Fresh
end OAI.Geometry.Hirsch.Layer.Stamp
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Foil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer

variable {I Bit : Type} [Fintype Bit] [DecidableEq Bit] [Fintype I] {coin : Coins Bit}
  {n : ℕ} {w : Board I n} {tag : Stamp Bit I} {k width : ℕ} {L b : ℝ}

structure Foil (coin : Coins Bit) (tag : Stamp Bit I) (k : ℕ) (rate L b : ℝ) where
  index : Finset I → Bit
  age : ∀ s, tag.age (index s) = k
  keys : ∀ s, tag.keys (index s) = s
  barrier : ∀ s, ¬tag.pin (index s)
  bias : ∀ s, coin.bias (index s) = Real.exp ((-4*L/b)*rate^s.card)
  positive : 0 < b
  nonneg : 0 ≤ L

namespace Foil

variable {pins : Pins coin.law I} (f : Foil coin tag k pins.rate L b)
  (B : Finset (Finset I))

def bits := B.image f.index

omit [Fintype I] in
theorem weight : coin.weight (f.bits B) = Real.exp ((-4*L/b)*pins.mass B) := by
  unfold Coins.weight bits
  rw [Finset.prod_image (fun s _ t _ he => (f.keys s).symm.trans ((congrArg tag.keys he).trans (f.keys t)))]
  unfold Pins.mass Pins.weight
  rw [Finset.mul_sum,Real.exp_sum]
  exact Finset.prod_congr rfl fun s _ => f.bias s

omit [Fintype I] in
theorem low (h : pins.mass B ≤ 2*b) : Real.exp (-8*L) ≤ coin.weight (f.bits B) := by
  rw [f.weight,Real.exp_le_exp,div_mul_eq_mul_div,le_div_iff₀ f.positive]
  nlinarith only [mul_le_mul_of_nonneg_left h f.nonneg]

omit [Fintype I] in
theorem high (h : b/4 ≤ pins.mass B) : coin.law.prob (Coins.All (f.bits B)) ≤ Real.exp (-L) := by
  rw [coin.all_prob,f.weight,Real.exp_le_exp,div_mul_eq_mul_div,div_le_iff₀ f.positive]
  nlinarith only [mul_le_mul_of_nonneg_left h f.nonneg]

omit [Fintype I] in
theorem visible (i : I)
    (hh : ∀ s ∈ B, s.Nonempty ∧ ∀ j ∈ s, w.place j ∈ w.home width i ∧ w.rank j < w.rank i) :
    ∀ c ∈ f.bits B, ¬tag.pin c ∧ c ∈ tag.scope w k width i := by
  intro c hc
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hn,hh⟩ := hh s hs
  simp only [Stamp.scope,Board.zone,Set.mem_ofPred_eq,f.age,f.keys,le_refl,true_and]
  exact ⟨f.barrier _,⟨hn,fun j hj => (hh j hj).1⟩,fun j hj => (hh j hj).2.le⟩

theorem independent {raw : coin.Raw I} {rule : Coins.Rules raw} (hr : tag.Visible w rule k width)
    (hide s : Finset I) (q : w.Round) (area : Set ℕ) (d : Bool) (R : ℕ) (j : I)
    (hh : ∀ t ∈ B, t.Nonempty ∧ ∀ g ∈ t, w.rank j < w.rank g) :
    coin.law.Independent (Coins.All (f.bits B)) (q.Cover area d R (rule.watch hide s) j) := by
  apply coin.independent (s := (↑(f.bits B))ᶜ)
  · rw [compl_compl]; exact Coins.reads_all _
  apply Board.Round.reads_cover
  intro g _ hg
  apply (hr.watch hide s g).mono
  intro c hc hc'
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hc'
  obtain ⟨⟨u,hu⟩,hlt⟩ := hh t ht
  have := hc.2.2 u ((f.keys _).symm ▸ hu)
  exact (hlt _ hu).not_ge (this.trans hg.le)

end Foil

namespace Board.Ledger

variable {Ω : Type} [Fintype Ω] {p : Law Ω} {pins : Pins p I}
  {K : ℕ} {gamma alpha : ℝ} {gate : Trial.Gates pins w.place K gamma alpha}
  {old r : w.Round} {area : Set ℕ} {d : Bool} {D : Depths K} {M A : ℝ}
  (ledger : Ledger gate old area d D M A) {i : I}

theorem support (hi : w.place i ∈ area) {s : Finset I} (hs : s ∈ ledger.book r i (flat D.limit)) :
    s.Nonempty ∧ ∀ j ∈ s, w.place j ∈ area ∧ w.rank j < w.rank i := by
  let c := ledger.core r hi base
  have hc := ledger.cut hi base hs
  have h := c.refines _ hc.1
  exact ⟨h.nonempty c.inhabited,fun _ hj => ⟨Round.keys_inside h hc.2 hj,c.falls.older h hc.2 _ hj⟩⟩

end Board.Ledger

def price (t : ℝ) (j : ℕ) := t/4 * 2^j

theorem price_low {t : ℝ} (ht : 0 < t) (j : ℕ) : t/4 ≤ price t j :=
  le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

theorem buckets {t m : ℝ} {J : ℕ} (hl : t/4 ≤ m) (hh : m < price t J) :
    ∃ j : Fin J, price t j ≤ m ∧ m < 2*price t j := by
  induction J with
  | zero => simp [price] at hh <;> linarith
  | succ J ih =>
    by_cases he : m < price t J
    · obtain ⟨j,hj⟩ := ih he
      exact ⟨j.castSucc,hj⟩
    · refine ⟨Fin.last J,le_of_not_gt he,?_⟩
      simpa [price,pow_succ',mul_left_comm] using hh

def bucket (t : ℝ) (J : ℕ) (m : ℝ) : Option (Fin J) :=
  if h : ∃ j : Fin J, price t j ≤ m ∧ m < 2*price t j then some h.choose else none

theorem bucket_high {t m : ℝ} {J : ℕ} {j : Fin J} (h : bucket t J m = some j) :
    price t j ≤ m ∧ m < 2*price t j := by
  unfold bucket at h
  split at h
  · rename_i hh; exact Option.some.inj h ▸ hh.choose_spec
  · contradiction

theorem bucket_low {t m : ℝ} {J : ℕ} (hh : m < price t J) (h : bucket t J m = none) : m < t/4 := by
  by_contra! he
  simp [bucket,buckets he hh] at h

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Tuning
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer

def depths (K cycles : ℕ) (hc : 0 < cycles) : ℕ → Board.Depths K
  | 0 => ⟨1,le_rfl⟩
  | k+1 => ⟨cycles*(2+(depths K cycles hc k).max),Nat.mul_pos hc (by omega)⟩

structure Dials where
  K : ℕ
  a : ℕ
  h : ℕ
  J : ℕ
  cycles : ℕ
  run : 0 < cycles
  tests : Thresholds K
  p : ℝ
  z : ℝ
  t : ℝ
  L : ℝ
  M : ℝ
  A : ℝ
  theta : ℝ
  gamma : ℝ

namespace Dials

variable (u : Dials)

def D := depths u.K u.cycles u.run
def rate (k : ℕ) := u.p*u.z^k
def margin (k : ℕ) := Real.exp (-8*u.L)^k
def cost (k : ℕ) := (k : ℝ)*((1+4^u.K)*u.tests.value u.K)
def err := Board.Ledger.factor u.a u.h ^ u.K * u.theta
def U := u.a*u.t
def loss := (u.K+1)*u.A*u.M
def key := (1+u.A)*u.p
def beta := 2*u.M*(u.K*(u.key+u.loss))
def capacity (k : ℕ) := Trial.Tests.capacity u.K (u.D k).max (u.D k).step
def error (k : ℕ) := u.capacity k*u.U*u.z^u.K + (u.K+1)*u.loss

structure Valid : Prop where
  keys : 2 ≤ u.K
  base : 2 ≤ u.a
  initial : 0 < u.p
  initial_le : u.p ≤ u.t
  target : u.t ≤ 1
  thin : 0 < u.z
  thin_le : u.z ≤ 1
  lambda : 0 ≤ u.L
  mass : 0 ≤ u.M
  link : 0 ≤ u.A
  scale : 0 < u.theta
  passage : 0 < u.gamma
  crude : u.U ≤ u.tests.value 0
  reliable : ∀ k ≤ u.h, u.gamma ≤ u.margin k ^ u.K - 2*u.K*u.cost (k+1)
  bounds : ∀ k < u.h, u.capacity k*u.U ≤ u.gamma*u.M ∧
    u.capacity k*(u.tests.value u.K+(u.K*(u.D k).max+(u.D k).step+1)*u.p) ≤ u.gamma*u.A
  compare : 3*u.beta < u.theta^2
  discard : u.key+u.loss ≤ u.theta
  rare : u.err ≤ u.t/32
  bins : u.M < price u.t u.J
  small : ∀ k < u.h, 2*u.p + u.error k + u.err + u.K*u.p*u.M ≤ u.t/4
  contraction : u.K*Real.exp (-u.L) ≤ 1/2
  stop : (u.K*Real.exp (-u.L))^u.cycles ≤ u.t/2

namespace Valid

variable {u} (v : u.Valid)
include v

theorem tpos : 0 < u.t := v.initial.trans_le v.initial_le
theorem crude_pos : 0 < u.U := mul_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) v.base) v.tpos
theorem rate_pos (k : ℕ) : 0 < u.rate k := mul_pos v.initial (pow_pos v.thin _)
theorem rate_le (k : ℕ) : u.rate k ≤ u.p := mul_le_of_le_one_right v.initial.le (pow_le_one₀ v.thin.le v.thin_le)
theorem loss_pos : 0 ≤ u.loss := mul_nonneg (mul_nonneg (by positivity) v.link) v.mass
theorem err_pos : u.theta ≤ u.err :=
  le_mul_of_one_le_left v.scale.le (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
theorem error_pos (k : ℕ) : 0 ≤ u.error k := by
  have := v.crude_pos
  have := v.thin
  have := v.loss_pos
  unfold error; positivity

end Valid

theorem cost_succ (k : ℕ) : u.cost (k+1) = u.cost k + (1+4^u.K)*u.tests.value u.K := by
  unfold cost; push_cast <;> ring

abbrev Scale := Fin u.h → Bool
abbrev Bin := Option (Fin u.J)

def dir (east : Bool) (bin : u.Bin) := if bin.isSome then east else !east

end Dials

namespace Board

open Coins

variable {I Bit : Type} [Fintype Bit] [DecidableEq Bit] [Fintype I] {coin : Coins Bit}
  {raw : coin.Raw I} {n : ℕ} {w : Board I n} {tag : Stamp Bit I} {k : ℕ} {u : Dials}

structure Stage (tag : Stamp Bit I) (u : Dials) (k : ℕ) (rule : Rules raw) (old : w.Round) (d : Bool) : Prop where
  rate : raw.rate = u.rate k
  visible : tag.Visible w rule k (u.a^k)
  capped : tag.Capped rule old (!d) (u.a^k) (u.D k).step u.t
  reliable : rule.Reliable w.place u.K (u.margin k) (u.cost k)

namespace Stage

variable {rule : Rules raw} {old : w.Round} {d : Bool}
  (G : Stage tag u k rule old d) (v : u.Valid)

def bad (u : Dials) (k : ℕ) (rule : Rules raw) (old : w.Round) (d : Bool) :=
  Stamp.bad rule old (!d) (u.a^(k+1)) (u.D k).step

def screened (u : Dials) (k : ℕ) (rule : Rules raw) (old : w.Round) (d : Bool) :=
  rule.screen u.tests (bad u k rule old d)

include G v in
theorem merge : tag.Capped rule old (!d) (u.a^(k+1)) (u.D k).step u.U := by
  rw [pow_succ]; exact G.capped.merge (by have := v.base; omega)

include G in
theorem view : tag.Visible w (screened u k rule old d) k (u.a^(k+1)) := by
  apply Stamp.Visible.screen
  rw [pow_succ]; exact G.visible.enlarge _

include G v in
theorem checked : (screened u k rule old d).Reliable w.place u.K (u.margin k) (u.cost (k+1)) := by
  rw [u.cost_succ]
  exact rule.reliable_screen _ _ G.reliable (fun g s _ hs => ((G.merge v).given g s hs).trans v.crude)

def gate (hk : k ≤ u.h) := (G.checked v).gates (v.reliable k hk) u.tests (bad u k rule old d)
  (fun _ _ h => h.2)

include G v in
theorem crude (hide s : Finset I) (hs : s ⊆ hide) (j : ℕ) (i : I) (hi : w.place i ∈ piece (u.a^(k+1)) j) :
    coin.law.prob (old.Cover (piece (u.a^(k+1)) j) (!d) (u.D k).step
      ((screened u k rule old d).watch hide s) i) ≤ u.U := by
  apply le_trans _ (((G.merge v) hide s hs j).bound i hi)
  apply coin.law.mono
  intro x hc
  exact hc.mono (Finset.sdiff_subset_sdiff (rule.screen_pass ..) Finset.Subset.rfl)

theorem ledger (hk : k < u.h) (j : ℕ) :
    Ledger (G.gate v hk.le) old (piece (u.a^(k+1)) j) d (u.D k) u.M u.A := by
  have h := v.bounds k hk
  have hr : raw.pins.rate ≤ u.p := G.rate.le.trans (v.rate_le k)
  apply Ledger.make v.passage (u.tests.positive _).le v.mass v.link
    ((G.checked v).resample _ _ _ _) h.1 ?_ ?_ ?_
  · apply le_trans _ h.2
    unfold Dials.capacity
    gcongr
  · intro x g hg hn
    rw [← w.home_eq hg]
    exact Stamp.available rule u.tests hn
  · intro i hi
    have hh := G.crude v ∅ ∅ Finset.Subset.rfl j i hi
    apply le_trans _ hh
    apply coin.law.mono
    intro x hc
    simp only [Round.Cover,Rules.watch,Raw.force_empty,Finset.sdiff_empty]
    exact hc

end Stage
end Board
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Refinement
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board.Stage

open Coins

variable {I Bit : Type} [Fintype Bit] [DecidableEq Bit] [Fintype I] {coin : Coins Bit}
  {raw fresh : coin.Raw I} {n : ℕ} {w : Board I n} {tag : Stamp Bit I} {k : ℕ} {u : Dials}
  {rule : Rules raw} {old mid q : w.Round} {d : Bool}
  (G : Stage tag u k rule old d) (v : u.Valid) (hk : k < u.h)

def scale (i : I) : u.Scale := (G.ledger v hk (w.place i / u.a^(k+1))).colors u.a u.h u.theta i
def band (mid : w.Round) (i : I) := (G.ledger v hk (w.place i / u.a^(k+1))).band mid i
def pick (mid : w.Round) (i : I) : u.Bin := bucket u.t u.J (raw.pins.mass (G.band v hk mid i))

theorem band_eq {i : I} {j : ℕ} (hi : w.place i ∈ piece (u.a^(k+1)) j) :
    G.band v hk mid i = (G.ledger v hk j).band mid i := by
  change w.place i / u.a^(k+1) = j at hi
  subst j; rfl

theorem key_le (j : ℕ) : (G.ledger v hk j).key ≤ u.key :=
  mul_le_mul_of_nonneg_left (G.rate.le.trans (v.rate_le k)) (by linarith [v.link])

theorem beta_le (j : ℕ) : (G.ledger v hk j).beta ≤ u.beta :=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add_left (G.key_le v hk j) _) (by positivity))
    (mul_nonneg (by norm_num) v.mass)

theorem rare (hn : n ≤ u.a^u.h) (hm : mid.Finer old) {c : u.Scale}
    (hl : mid.Links d (fun i => G.scale v hk i = c)) (j : ℕ) (i : I)
    (hi : w.place i ∈ piece (u.a^(k+1)) j) (he : w.Shore d i) :
    raw.pins.mass (((G.ledger v hk j).book mid i (flat (u.D k).limit)).filter
      (fun s => mid.Straddles d s (piece (u.a^(k+1)) j) i)) ≤ u.err := by
  let L := G.ledger v hk j
  have suff : ∀ i, G.scale v hk i = c → w.place i ∈ piece (u.a^(k+1)) j → L.colors u.a u.h u.theta i = c := by
    intro x h hx
    change w.place x / u.a^(k+1) = j at hx
    exact (congrArg (fun z => (G.ledger v hk z).colors u.a u.h u.theta x) hx.symm).trans h
  apply L.straddlers hm (by have := v.base; omega) hn v.scale
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (G.beta_le v hk j) (by norm_num)) v.compare)
    ((add_le_add_left (G.key_le v hk j) _).trans v.discard) (color := c) ?_ hi he
  refine ⟨fun i h => suff _ (hl.east i h),fun i h => ?_⟩
  obtain ⟨y,hy,hm,hv,hh⟩ := hl.west i h
  exact ⟨y,hy,hm,hv,suff _ hh⟩

variable (foil : ∀ j : Fin u.J, Foil coin tag (k+1) raw.pins.rate u.L (price u.t j))

def bars (mid : w.Round) (i : I) : Finset Bit :=
  match G.pick v hk mid i with
  | none => ∅
  | some j => (foil j).bits (G.band v hk mid i)

theorem support (mid : w.Round) (i : I) (b : Bit) (h : b ∈ G.bars v hk foil mid i) :
    ¬tag.pin b ∧ b ∈ tag.scope w (k+1) (u.a^(k+1)) i := by
  unfold bars at h
  split at h
  · simp at h
  · rename_i j _
    let L := G.ledger v hk (w.place i / u.a^(k+1))
    exact (foil j).visible _ i (fun _ hs => L.support rfl (L.band_sub hs)) b h

theorem barrier_bound (mid : w.Round) (i : I) :
    Real.exp (-8*u.L) ≤ coin.weight (G.bars v hk foil mid i) := by
  unfold bars
  split
  · simp [Coins.weight,v.lambda]
  · rename_i j h
    exact (foil j).low _ (bucket_high h).2.le

variable (hf : tag.Fresh fresh k)

def advance (mid : w.Round) := hf.advance G.view (G.bars v hk foil mid) (G.support v hk foil mid)

theorem visible_next (mid : w.Round) : tag.Visible w (G.advance v hk foil hf mid) (k+1) (u.a^(k+1)) :=
  hf.visible G.view _ _

theorem reliable_next (mid : w.Round) :
    (G.advance v hk foil hf mid).Reliable w.place u.K (u.margin (k+1)) (u.cost (k+1)) := by
  rw [Dials.margin,pow_succ (Real.exp _)]
  exact hf.reliable G.view _ _ (Real.exp_pos _) (by simp [v.lambda]) (G.barrier_bound v hk foil mid) (G.checked v)

variable (hide s : Finset I) (hs : s ⊆ hide)

def draw := hf.draw G.view (G.gate v hk.le) rfl hide s hs

theorem thin (x : Table Bit) : (G.advance v hk foil hf mid).watch hide s x ⊆ (G.draw v hk hf hide s hs).thin x :=
  fun g hg => (hf.watched G.view _ rfl hide s hs _ _ x g hg).1

theorem switched (hn : n ≤ u.a^u.h) (hm : mid.Finer old) (hq : q.Finer mid) {c : u.Scale}
    (hl : mid.Links d (fun i => G.scale v hk i = c)) {bin : Fin u.J}
    (hl' : q.Links d (fun i => G.pick v hk mid i = some bin)) (j : ℕ) :
    (G.ledger v hk j).Switched (G.draw v hk hf hide s hs) mid q (fun i => G.pick v hk mid i = some bin)
      ((G.advance v hk foil hf mid).watch hide s) (price u.t bin) u.err (Real.exp (-u.L)) u.U := by
  have hlow := price_low v.tpos bin.val
  have ht := v.tpos
  have key : 0 ≤ u.key := (G.ledger v hk j).positive.2.1.trans (G.key_le v hk j)
  refine ⟨hm,hq,hl',G.thin v hk foil hf hide s hs,G.crude v hide s hs j,G.rare v hk hn hm hl j,
    ?_,(foil bin).positive,?_,?_,(Real.exp_pos _).le,?_⟩
  · intro i hi hp
    rw [← G.band_eq v hk hi]
    exact (bucket_high hp).1
  · change u.err + u.loss ≤ _
    linarith [v.err_pos,v.discard,v.rare]
  · nlinarith [G.beta_le v hk j,v.compare,v.err_pos,v.rare,v.scale]
  intro B hB
  refine ⟨_,(foil bin).high B hB,?_,fun g hh R =>
    (foil bin).independent B (G.visible_next v hk foil hf mid) hide s q _ d R g hh⟩
  intro g hg hp hsub x hx
  have hh := (hf.watched G.view (G.gate v hk.le) rfl hide s hs _ _ x g hx).2
  change All (G.bars v hk foil mid g) x at hh
  rw [bars,hp,G.band_eq v hk hg] at hh
  exact fun b hb => hh _ (Finset.image_mono _ hsub hb)

end OAI.Geometry.Hirsch.Layer.Board.Stage
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Stages
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board.Stage

open Coins

variable {I Bit : Type} [Fintype Bit] [DecidableEq Bit] [Fintype I] {coin : Coins Bit}
  {raw fresh : coin.Raw I} {n : ℕ} {w : Board I n} {tag : Stamp Bit I} {k : ℕ} {u : Dials}
  {rule : Rules raw} {old mid q : w.Round} {d : Bool}
  (G : Stage tag u k rule old d) (v : u.Valid) (hk : k < u.h)
  (foil : ∀ j : Fin u.J, Foil coin tag (k+1) raw.pins.rate u.L (price u.t j))
  (hf : tag.Fresh fresh k) (hz : fresh.rate = u.z)

include hz in
theorem error_eq (j : ℕ) : (G.ledger v hk j).error u.U fresh.pins.rate = u.error k := by
  change (G.ledger v hk j).error u.U fresh.rate = _
  rw [hz]; rfl

include v hk G in
theorem small : 2*raw.pins.rate + u.error k + u.err + u.K*raw.pins.rate*u.M ≤ u.t/4 := by
  have h : raw.pins.rate ≤ u.p := G.rate.le.trans (v.rate_le k)
  apply le_trans _ (v.small k hk)
  have := v.mass
  gcongr

include hz in
theorem next (hn : n ≤ u.a^u.h) (hm : mid.Finer old) (hq : q.Finer mid) {c : u.Scale}
    (hl : mid.Links d (fun i => G.scale v hk i = c)) {bin : u.Bin}
    (hl' : q.Links d (fun i => G.pick v hk mid i = bin)) :
    Stage tag u (k+1) (G.advance v hk foil hf mid) q (!(u.dir d bin)) := by
  have hr := G.visible_next v hk foil hf mid
  refine ⟨?_,hr,?_,G.reliable_next v hk foil hf mid⟩
  · change raw.rate * fresh.rate = _
    rw [G.rate,hz]; simp [Dials.rate,pow_succ,mul_assoc]
  rw [Bool.not_not]
  apply hr.capped v.tpos.le
  intro hide s hs i
  let j := w.place i / u.a^(k+1)
  let area := piece (u.a^(k+1)) j
  have hi : w.place i ∈ area := rfl
  let L := G.ledger v hk j
  let draw := G.draw v hk hf hide s hs
  let select := (G.advance v hk foil hf mid).watch hide s
  have hthin : ∀ x, select x ⊆ draw.thin x := G.thin v hk foil hf hide s hs
  have herr := G.error_eq v hk hz j
  have small := G.small v hk
  have hpos := v.scale.le.trans v.err_pos
  change coin.law.prob (q.Cover area (u.dir d bin) (u.cycles*(2+(u.D k).max)) select i) ≤ u.t
  cases bin with
  | some b =>
    have h := G.switched v hk foil hf hide s hs hn hm hq hl hl' j
    have hh := h.iterate v.tpos.le hpos v.crude_pos.le (by rw [herr]; exact small) v.contraction u.cycles hi
    exact hh.trans (by linarith [v.stop])
  | none =>
    have bound : ∀ y, G.pick v hk mid y = none → w.Shore d y → w.place y ∈ area →
        coin.law.prob (q.Cover area (!d) (u.D k).max select y) ≤ u.error k + u.t/4 := by
      intro y hy _ hya
      have mass : raw.pins.mass (L.band mid y) ≤ u.M :=
        (raw.pins.mass_mono L.band_sub).trans (L.bound hm hya (fun _ => Ledger.base)).mass
      have low : raw.pins.mass (L.band mid y) ≤ u.t/4 := by
        unfold pick at hy
        rw [G.band_eq v hk hya] at hy
        exact (bucket_low (mass.trans_lt v.bins) hy).le
      have hh := L.neutral draw hm hya (G.crude v hide s hs j y hya)
      rw [herr] at hh
      apply le_trans _ (hh.trans (add_le_add_right low _))
      exact coin.law.mono fun x h => (hq.test le_rfl _ h).mono (hthin x)
    have red := hl'.reduce (!d) hi (fun x => (hthin x).trans (draw.pinned x))
      (add_nonneg (v.error_pos k) (div_nonneg v.tpos.le (by norm_num))) bound
    have hsize : 2+(u.D k).max ≤ u.cycles*(2+(u.D k).max) := Nat.le_mul_of_pos_left _ u.run
    apply le_trans _ (red.trans (show _ ≤ u.t by
      have hh : 0 ≤ (u.K : ℝ)*raw.pins.rate*u.M := mul_nonneg (mul_nonneg (by positivity) raw.pos.le) v.mass
      linarith [v.tpos]))
    exact coin.law.mono fun _ h => Round.test_mono _ _ _ _ (fun _ => hsize) _ h

include v in
theorem initial (hr : tag.Tagged raw 0) (hp : raw.rate = u.p) (r : w.Round) (d : Bool) :
    Stage tag u 0 (Rules.initial raw) r d := by
  have hv : tag.Visible w (Rules.initial raw) 0 (u.a^0) :=
    ⟨hr,by simp [Rules.initial],fun _ _ _ _ => rfl⟩
  refine ⟨by simpa [Dials.rate] using hp,hv,?_,?_⟩
  swap
  · simpa [Dials.margin,Dials.cost] using Rules.initial_reliable raw w.place u.K
  apply hv.capped v.tpos.le
  intro hide s hs i
  let area := w.home (u.a^0) i
  obtain ⟨l,hl,hh⟩ := r.spine (i := i) (area := area) rfl (!d)
  have hsize : l.toFinset.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro g hg j hj
    have h₁ := hh g (List.mem_toFinset.mp hg)
    have h₂ := hh j (List.mem_toFinset.mp hj)
    apply h₁.unique h₂
    simpa [area,home,piece] using h₁.info.2.1.trans h₂.info.2.1.symm
  have hprob := raw.pins.extra_hit ∅ l.toFinset (Finset.disjoint_empty_right _)
  simp only [Pins.weight,Finset.card_empty,pow_zero,mul_one,Finset.empty_subset,true_and] at hprob
  have hraw : l.toFinset.card * raw.pins.rate ≤ u.t :=
    (mul_le_of_le_one_left raw.pos.le (by exact_mod_cast hsize)).trans (hp.le.trans v.initial_le)
  apply le_trans _ (hprob.trans hraw)
  apply coin.law.mono
  intro x hc
  obtain ⟨g,hg,hm⟩ := hc l hl
  exact ⟨g,List.mem_toFinset.mpr hg,(Rules.initial raw).watch_pin hs x hm⟩

end OAI.Geometry.Hirsch.Layer.Board.Stage
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Growth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Filter

namespace OAI.Geometry.Hirsch.Layer.Growth

def E (r : ℕ) (x : ℝ) := Real.exp ((r : ℝ)*Real.log 2*x)

theorem pos (r : ℕ) (x : ℝ) : 0 < E r x := Real.exp_pos _

theorem mul (r : ℕ) (x y : ℝ) : E r x * E r y = E r (x+y) := by
  unfold E; rw [← Real.exp_add,mul_add]

theorem pow (r : ℕ) (x : ℝ) (k : ℕ) : E r x ^ k = E r (x*k) := by
  unfold E; rw [← Real.exp_nat_mul]; congr 1; ring

theorem mono (r : ℕ) {x y : ℝ} (h : x ≤ y) : E r x ≤ E r y := by
  unfold E; gcongr

def Order (f : ℕ → ℝ) (x : ℝ) := ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in atTop, |f r| ≤ c*E r x

def thresholds (K r : ℕ) (F : ℝ) (hF : 0 ≤ F) : Thresholds K where
  value j := E r (-F*3^(K-j))
  positive _ := pos ..
  mono := by
    intro i j hij
    apply mono
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hF)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  ratio := by
    intro j hj
    rw [pow,mul]
    apply mono
    rw [show K-j = K-(j+1)+1 by omega,pow_succ,Nat.sub_self,pow_zero]
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := K-(j+1))) hF
    push_cast
    linarith

end OAI.Geometry.Hirsch.Layer.Growth
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Calibration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Filter

namespace OAI.Geometry.Hirsch.Layer.Growth

def exponent (K : ℕ) := 100*K*3^K+2

structure Plan where
  K : ℕ
  h : ℕ
  enough : 2 ≤ K

namespace Plan

variable (p : Plan)

def T := exponent p.K
def N := 16*(p.h+1)*p.K
def rounds := p.N*(p.T+1)

theorem npos : 0 < p.N := by have := p.enough; unfold N; positivity

def dial (r : ℕ) : Dials where
  K := p.K
  a := 2^r
  h := p.h
  J := 4*r+2
  cycles := p.rounds
  run := Nat.mul_pos p.npos (by omega)
  tests := thresholds p.K r (100*p.K) (by positivity)
  p := E r (-2*p.T)
  z := E r (-4/p.K)
  t := E r (-p.T)
  L := r*Real.log 2/p.N
  M := E r (3-p.T)
  A := E r (-32*p.K)
  theta := E r (-(p.T : ℝ)-4*p.K)
  gamma := E r (-1)

end Plan
end OAI.Geometry.Hirsch.Layer.Growth
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Sizing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Filter

namespace OAI.Geometry.Hirsch.Layer

def Dials.count (u : Dials) := (2^u.h * (u.J+1))^u.h

namespace Growth.Plan

variable (p : Plan)

def forMoves (m : ℕ) (hm : 0 < m) : Plan := ⟨64*m,32*exponent (64*m)*m,by omega⟩

end Growth.Plan

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Stock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Dials

variable (u : Dials)

def History : ℕ → Type
  | 0 => Unit
  | k+1 => (History k × u.Scale) × u.Bin

instance histories (k : ℕ) : Fintype (u.History k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ k ih =>
    letI := ih
    exact inferInstanceAs (Fintype ((u.History k × u.Scale) × u.Bin))

theorem card_history (k : ℕ) : Fintype.card (u.History k) = (2^u.h*(u.J+1))^k := by
  induction k with
  | zero => change Fintype.card Unit = 1; exact Fintype.card_unique
  | succ k ih =>
    change Fintype.card ((u.History k × u.Scale) × u.Bin) = _
    simp [ih,Scale,Bin,pow_succ,mul_assoc]

abbrev Ticket := Σ k : Fin u.h, (u.History k × u.Scale) × Option u.Bin

def ticket {k : ℕ} (hk : k < u.h) (prev : u.History k) (c : u.Scale) (bin : Option u.Bin) : u.Ticket :=
  ⟨⟨k,hk⟩,(prev,c),bin⟩

def phase (a : u.Ticket) := 2*a.1.val + if a.2.2.isSome then 1 else 0

def east : ∀ k, u.History k → Bool
  | 0,_ => true
  | k+1,c => !(u.dir (east k c.1.1) c.2)

def side (a : u.Ticket) := u.east a.1 a.2.1.1

abbrev Cell (I : Type) := Fin (u.h+1) × (I ⊕ (Fin u.J × Finset I))

variable {I : Type} [Fintype I]

def stamp : Stamp (u.Cell I) I where
  age b := b.1
  keys b := b.2.elim (fun i => {i}) Prod.snd
  pin b := b.2.isLeft

def bias (b : u.Cell I) : ℝ :=
  match b.2 with
  | .inl _ => if b.1.val = 0 then u.p else u.z
  | .inr (j,s) => Real.exp ((-4*u.L/price u.t j)*u.rate (b.1.val-1)^s.card)

variable {u} (v : u.Valid)

def Valid.coin : Coins (u.Cell I) where
  bias := u.bias
  pos := by
    rintro ⟨k,i | ⟨j,s⟩⟩
    · simp only [bias]; split <;> first | exact v.initial | exact v.thin
    · exact Real.exp_pos _
  le_one := by
    rintro ⟨k,i | ⟨j,s⟩⟩
    · simp only [bias]; split <;> first | exact v.initial_le.trans v.target | exact v.thin_le
    apply Real.exp_le_one_iff.mpr
    apply mul_nonpos_of_nonpos_of_nonneg _ (pow_nonneg (v.rate_pos _).le _)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [v.lambda]) (by linarith [price_low v.tpos j.val,v.tpos])

namespace Valid

def atom (k : Fin (u.h+1)) : (v.coin (I := I)).Raw I where
  bits i := {(k,.inl i)}
  rate := if k.val = 0 then u.p else u.z
  pos := by split <;> first | exact v.initial | exact v.thin
  weight i := by simp [Coins.weight,coin,bias]
  unique i j h := by simp [h]

omit [Fintype I] in
theorem tagged (k : Fin (u.h+1)) : u.stamp.Tagged (v.atom (I := I) k) k.val := by
  intro i b hb
  obtain rfl := Finset.mem_singleton.mp hb
  exact ⟨rfl,le_rfl,rfl⟩

def fresh {k : ℕ} (hk : k < u.h) := v.atom (I := I) ⟨k+1,by omega⟩

omit [Fintype I] in
theorem fresh_tag {k : ℕ} (hk : k < u.h) : u.stamp.Fresh (v.fresh (I := I) hk) k :=
  ⟨v.tagged _,fun _ _ hb => by rw [Finset.mem_singleton.mp hb]; rfl⟩

def foil {k : ℕ} (hk : k < u.h) {r : ℝ} (he : r = u.rate k) (j : Fin u.J) :
    Foil (v.coin (I := I)) u.stamp (k+1) r u.L (price u.t j) where
  index s := (⟨k+1,by omega⟩,.inr (j,s))
  age _ := rfl
  keys _ := rfl
  barrier _ := by simp [stamp]
  bias _ := by simp [coin,bias,he]
  positive := by linarith [price_low v.tpos j.val,v.tpos]
  nonneg := v.lambda

end Valid
end OAI.Geometry.Hirsch.Layer.Dials
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Network
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board

structure Network (u : Dials) (I : Type) where
  w : Board I (u.a^u.h)
  slot : u.Ticket → I → I
  same : ∀ a i, w.layer (slot a i) = w.layer i
  jump : ∀ a i, slot a i ≠ i → w.live i ∧ w.rank (slot a i) < w.rank i

namespace Network

variable {u : Dials} {I : Type} (Q : Network u I)

def first : Q.w.Round where
  mark i _ := Q.w.Middle i ∧ Q.w.live i
  middle _ _ h := h
  jump _ _ _ := False
  localJump _ _ _ h := h.elim

def refine (r : Q.w.Round) (a : u.Ticket) (P : I → Prop) : Q.w.Round where
  mark i e := r.mark i e ∧ (if e = u.side a then P (Q.w.step i e)
    else Q.w.live (Q.slot a i) ∧ P (Q.w.step (Q.slot a i) (u.side a)))
  middle i e h := r.middle i e h.1
  jump i e j := r.jump i e j ∨ e = !(u.side a) ∧ Q.slot a i = j ∧ j ≠ i
  localJump := by
    rintro i e j (h | ⟨_,rfl,hn⟩)
    · exact r.localJump _ _ _ h
    · exact ⟨(Q.jump a i hn).1,Q.same a i,(Q.jump a i hn).2⟩

theorem finer (r : Q.w.Round) (a : u.Ticket) (P : I → Prop) : (Q.refine r a P).Finer r :=
  ⟨fun _ _ h => h.1,fun _ _ _ h => .inl h⟩

theorem links (r : Q.w.Round) (a : u.Ticket) (P : I → Prop) :
    (Q.refine r a P).Links (u.side a) P := by
  constructor
  · intro i h; simpa [refine] using h.2
  intro i h
  have hh : Q.w.live (Q.slot a i) ∧ P (Q.w.step (Q.slot a i) (u.side a)) := by simpa using h.2
  have hmid := (r.middle _ _ h.1).1
  refine ⟨Q.slot a i,?_,by simpa [Board.Middle,Q.same] using hmid,hh⟩
  by_cases he : Q.slot a i = i
  · exact .inl he
  · exact .inr (.inr ⟨rfl,rfl,he⟩)

variable [Fintype I] (v : u.Valid)

structure Process (k : ℕ) (c : u.History k) where
  raw : (v.coin (I := I)).Raw I
  rule : Coins.Rules raw
  round : Q.w.Round
  stage : Board.Stage u.stamp u k rule round (u.east k c)

namespace Process

variable {Q v} {k : ℕ} {c : u.History k} (g : Q.Process v k c) (hk : k < u.h) (s : u.Scale) (b : u.Bin)

def mid := Q.refine g.round (u.ticket hk c s none) (fun i => g.stage.scale v hk i = s)

def last := Q.refine (g.mid hk s) (u.ticket hk c s (some b)) (fun i => g.stage.pick v hk (g.mid hk s) i = b)

def succ : Q.Process v (k+1) ((c,s),b) where
  raw := g.raw.join (v.fresh hk) ((v.fresh_tag hk).separate g.stage.view)
  rule := g.stage.advance v hk (v.foil hk g.stage.rate) (v.fresh_tag hk) (g.mid hk s)
  round := g.last hk s b
  stage := g.stage.next v hk _ _ rfl le_rfl (Q.finer ..) (Q.finer ..) (Q.links ..) (Q.links ..)

def checked := Board.Stage.screened u k g.rule g.round (u.east k c)

end Process

def process : ∀ k, k ≤ u.h → (c : u.History k) → Q.Process v k c
  | 0,_,_ => ⟨v.atom 0,Coins.Rules.initial _,Q.first,Board.Stage.initial v (v.tagged 0) rfl _ _⟩
  | k+1,hk,c => (process k (by omega) c.1.1).succ (by omega) c.1.2 c.2

def want (a : u.Ticket) (i : I) :=
  let hk := a.1.isLt
  let g := Q.process v a.1.val hk.le a.2.1.1
  match a.2.2 with
  | none => g.stage.scale v hk i = a.2.1.2
  | some b => g.stage.pick v hk (g.mid hk a.2.1.2) i = b

def done (c : u.History u.h) := Q.process v u.h le_rfl c

def passes (c : u.History u.h) (x : Table (u.Cell I)) (i : I) := i ∈ (Q.done v c).checked.pass x

end Network
end OAI.Geometry.Hirsch.Layer.Board
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Agreement
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board.Network

variable {u : Dials} {X Y Z : Type} (Q : Network u X) (Q' : Network u Y) (f : X → Y) (p : ℕ)

def Agree : ℕ → X → Prop
  | 0,_ => True
  | R+1,i => Q.w.layer i = Q'.w.layer (f i) ∧ (Q.w.live i ↔ Q'.w.live (f i)) ∧
      (∀ d, Q.w.live i → f (Q.w.step i d) = Q'.w.step (f i) d ∧ Agree R (Q.w.step i d)) ∧
      ∀ a, u.phase a < p → f (Q.slot a i) = Q'.slot a (f i) ∧ Agree R (Q.slot a i)

variable {Q Q' f p} {R S : ℕ} {i : X}

def Fits (Q : Network u X) (p : ℕ) (r : Q.w.Round) :=
  ∀ i d j, r.jump i d j → ∃ a, u.phase a < p ∧ d = !(u.side a) ∧ Q.slot a i = j

structure Matches (Q : Network u X) (Q' : Network u Y) (e : X ≃ Y) (p R : ℕ)
    (r : Q.w.Round) (r' : Q'.w.Round) : Prop where
  fits : Q.Fits p r
  fits' : Q'.Fits p r'
  mark : ∀ i, Q.Agree Q' e p R i → ∀ d, r.mark i d ↔ r'.mark (e i) d
  jump : ∀ i, Q.Agree Q' e p R i → ∀ d j, r.jump i d j ↔ r'.jump (e i) d (e j)

end OAI.Geometry.Hirsch.Layer.Board.Network
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_LocalTests
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board.Network

def size (u : Dials) := u.a^u.h*3

def total (u : Dials) (b : Budget) := ∑ j ∈ Finset.range (size u), b j

end OAI.Geometry.Hirsch.Layer.Board.Network
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Relabel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Dials

variable {I : Type} (u : Dials) (e : Equiv.Perm I)

def cells : Equiv.Perm (u.Cell I) :=
  (Equiv.refl _).prodCongr (e.sumCongr ((Equiv.refl _).prodCongr e.finsetCongr))

def tables := (u.cells e).arrowCongr (Equiv.refl Bool)

end OAI.Geometry.Hirsch.Layer.Dials

namespace OAI.Geometry.Hirsch.Layer.Pins

variable {I Ω : Type} [Fintype Ω] {p : Law Ω} {pins pins' : Pins p I}
  {e : Equiv.Perm I} {f : Equiv.Perm Ω}

structure Equivariant (pins pins' : Pins p I) (e : Equiv.Perm I) (f : Equiv.Perm Ω) : Prop where
  rate : pins.rate = pins'.rate
  law : ∀ E, p.prob (fun x => E (f x)) = p.prob E
  success : ∀ i x, i ∈ pins.success x ↔ e i ∈ pins'.success (f x)

end OAI.Geometry.Hirsch.Layer.Pins
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_LocalBooks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board.Network

variable {u : Dials} {I Ω : Type} [Fintype I] [Fintype Ω] {Q Q' : Network u I} {e : Equiv.Perm I}
  {p R S : ℕ} {r : Q.w.Round} {r' : Q'.w.Round} {i : I} {area : Set ℕ} {d : Bool}
  {law : Law Ω} {pins pins' : Pins law I} {K : ℕ} {gamma alpha : ℝ}
  {g : Trial.Gates pins Q.w.place K gamma alpha} {g' : Trial.Gates pins' Q'.w.place K gamma alpha}
  {f : Equiv.Perm Ω}

def Related (Q Q' : Network u I) (e : Equiv.Perm I) (p R : ℕ) (f : Equiv.Perm Ω)
    (a a' : Ω → Finset I) := ∀ i, Q.Agree Q' e p R i → ∀ x, i ∈ a x ↔ e i ∈ a' (f x)

namespace Matches

variable (m : Q.Matches Q' e p R r r') (hp : Q.Related Q' e p R f g.pass g'.pass)
  {a b : Budget} {s : Finset I}

variable {D : Depths K} {M A : ℝ} {old : Q.w.Round} {old' : Q'.w.Round}
  (L : Ledger g old area d D M A) (L' : Ledger g' old' area d D M A)

def span (u : Dials) (D : Depths K) := 1+size u*D.max

end Matches
end OAI.Geometry.Hirsch.Layer.Board.Network
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Tracks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board.Network

variable {u : Dials} {I : Type} [Fintype I] {Q Q' : Network u I} {e : Equiv.Perm I}
  {p R k : ℕ} {v : u.Valid} {c : u.History k}

def reach (u : Dials) (k : ℕ) := Matches.span u (u.D k)

def radius (u : Dials) : ℕ → ℕ
  | 0 => 1
  | k+1 => radius u k + reach u k + reach u k + 2 + reach u k + 2

def checkRadius (u : Dials) (k : ℕ) := radius u k + reach u k
def midRadius (u : Dials) (k : ℕ) := checkRadius u k + reach u k + 2

structure Tracks (e : Equiv.Perm I) (p : ℕ) (g : Q.Process v k c) (g' : Q'.Process v k c) : Prop where
  pins : g.raw.pins.Equivariant g'.raw.pins e (u.tables e)
  round : Q.Matches Q' e p (radius u k) g.round g'.round
  pass : Q.Related Q' e p (radius u k) (u.tables e) g.rule.pass g'.rule.pass

end OAI.Geometry.Hirsch.Layer.Board.Network
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Locality
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board.Network

variable {u : Dials} {I : Type} [Fintype I] {Q Q' : Network u I} {e : Equiv.Perm I}
  {p k : ℕ} (v : u.Valid)

def window (u : Dials) := radius u (u.h+1)

def Enrolled (u : Dials) : ∀ k, u.History k → u.Ticket → Prop
  | 0,_,_ => False
  | k+1,c,a => Enrolled u k c.1.1 a ∨ ∃ hk : k < u.h,
      a = u.ticket hk c.1.1 c.1.2 none ∨ a = u.ticket hk c.1.1 c.1.2 (some c.2)

def accepts (Q : Network u I) (v : u.Valid) (a : u.Ticket) (i : I) (d : Bool) :=
  if d = u.side a then Q.want v a (Q.w.step i d)
  else Q.w.live (Q.slot a i) ∧ Q.want v a (Q.w.step (Q.slot a i) (u.side a))

end OAI.Geometry.Hirsch.Layer.Board.Network
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Neighborhood
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer

abbrev Edges (X L : Type) := X → L → X

namespace Edges

variable {X L A : Type} [Fintype L] (f : Edges X L)

def ball : ℕ → X → Finset X
  | 0,i => {i}
  | k+1,i => insert i (Finset.univ.biUnion fun l => ball k (f i l))

def bound (L : Type) [Fintype L] (k : ℕ) := (Fintype.card L+1)^k

def View (L A : Type) : ℕ → Type
  | 0 => A
  | k+1 => View L A k × (L → View L A k)

instance viewFinite [Fintype A] (k : ℕ) : Fintype (View L A k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype A)
  | succ k ih =>
    letI := ih
    exact inferInstanceAs (Fintype (View L A k × (L → View L A k)))

def view (a : X → A) : ∀ k, X → View L A k
  | 0,i => a i
  | k+1,i => (view a k i,fun l => view a k (f i l))

def tally (a : X → A) (k : ℕ) (i : X) := (f.ball k i).image a

def score (a : X → A) (S : Finset A) (m : ℕ) (i : X) :=
  ∑ k ∈ Finset.range (m+1), ((f.tally a k i) ∩ S).card

end Edges
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Realization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board.Network

abbrev Action (u : Dials) := Bool ⊕ u.Ticket

variable {X I : Type} {u : Dials} (Q : Network u X) (p : ℕ)

def edges : Edges X (Action u) := fun i a =>
  match a with
  | .inl d => if Q.w.live i then Q.w.step i d else i
  | .inr a => if u.phase a < p then Q.slot a i else i

def ball := (Q.edges p).ball

variable {Q p} {i : X} {R : ℕ}

structure Consistent (Q : Network u X) (p : ℕ) (A : Finset X) (f : X → I) (rank : X → ℕ) : Prop where
  layer : ∀ i j, f i = f j → Q.w.layer i = Q.w.layer j
  live : ∀ i j, f i = f j → (Q.w.live i ↔ Q.w.live j)
  height : ∀ i j, f i = f j → rank i = rank j
  next : ∀ i ∈ A, ∀ j ∈ A, f i = f j → ∀ a, f (Q.edges p i a) = f (Q.edges p j a)
  falls : ∀ i ∈ A, ∀ a, Q.edges p i a ≠ i → rank (Q.edges p i a) < rank i

end OAI.Geometry.Hirsch.Layer.Board.Network
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Names
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board

namespace Naming

variable (u : Dials)

def P := 2*u.h
def R := Network.window u + 2 + Network.size u * (u.D u.h).step
def M := 2*Edges.bound (Network.Action u) (R u)
def H := 2*(P u+1)*(M u)^2+1
def N := H u^(P u+1)

theorem Hpos : 0 < H u := Nat.zero_lt_succ _
theorem Npos : 0 < N u := pow_pos (Hpos u) _

abbrev Radii := Fin (N u)
abbrev Label := Bool ⊕ (u.Ticket × Radii u)
abbrev Symbol := Fin (Edges.bound (Label u) (M u+1)+1)
abbrev NodeData := Fin (Network.size u) × Bool × (Fin (M u+1) → Finset (Symbol u))
def NodeName := Σ r : Radii u, Edges.View (Label u) (NodeData u) r.val

instance instFintypeNodeName : Fintype (NodeName u) := inferInstanceAs (Fintype (Σ r : Radii u, Edges.View (Label u) (NodeData u) r.val))

def length (p : ℕ) := H u^(P u-p)
def block (p r : ℕ) := r / length u p

end Naming

open Naming

structure Legs (u : Dials) (X : Type) where
  w : Board X (u.a^u.h)
  along : X → Bool → X → Prop
  info : ∀ i d j, along i d j → w.Middle i ∧ w.live i ∧ w.live j ∧
    w.layer j = w.layer i ∧ w.step j d = w.step i d ∧ (j = i ∨ w.rank j < w.rank i)

namespace Legs

variable {u : Dials} {X : Type} (L : Legs u X)

structure Node (i : X) where
  slot : u.Ticket → Radii u → X
  valid : ∀ a r, slot a r = i ∨ L.along i (!(u.side a)) (slot a r)
  symbol : Symbol u

def empty (i : X) : L.Node i := ⟨fun _ _ => i,fun _ _ => .inl rfl,0⟩

abbrev Decoration := ∀ i, L.Node i

namespace Decoration

variable {L} (A : L.Decoration)

def active (r : Radii u) : Network u X where
  w := L.w
  slot a i := (A i).slot a r
  same a i := ((A i).valid a r).elim (congrArg L.w.layer) (fun h => (L.info _ _ _ h).2.2.2.1)
  jump a i hn := by
    have hh := L.info _ _ _ (((A i).valid a r).resolve_left hn)
    exact ⟨hh.2.1,hh.2.2.2.2.2.resolve_left hn⟩

def fan : Edges X (Label u) := fun i a => match a with
  | .inl d => if L.w.live i then L.w.step i d else i
  | .inr (t,r) => (A i).slot t r

def symbol (i : X) := (A i).symbol

def data (i : X) : NodeData u := (⟨L.w.layer i,L.w.bound i⟩,decide (L.w.live i),
  fun k => A.fan.tally A.symbol k i)

def name (r : Radii u) (i : X) : NodeName u := ⟨r,A.fan.view A.data r i⟩

def Safe := ∀ i j, j ∈ A.fan.ball (M u+1) i → L.w.rank j < L.w.rank i → A.symbol i ≠ A.symbol j

def Fixed := ∀ i a (r s : Radii u), block u (u.phase a) r.val = block u (u.phase a) s.val → (A i).slot a r = (A i).slot a s

def Break (r : ℕ) (i j : X) := A.fan.view A.data r i = A.fan.view A.data r j ∧
  A.fan.view A.data (r+1) i ≠ A.fan.view A.data (r+1) j

end Decoration
end Legs
end OAI.Geometry.Hirsch.Layer.Board
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Decoration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board

namespace Legs.Decoration

open Naming

variable {u : Dials} {X : Type} {L : Legs u X} (A : L.Decoration) (v : u.Valid)

def Earn (a : u.Ticket) (bin : ℕ) (g : X) :=
  ∀ s : Radii u, block u (u.phase a) s = bin → ∀ Q : Network u (NodeName u),
    (A.active s).Agree Q (A.name s) (u.phase a) (Network.window u) g → Q.want v a (A.name s g)

def Promised (i : X) := ∀ a (r : Radii u) j, L.along i (!(u.side a)) j →
  A.Earn v a (block u (u.phase a) r) (L.w.step j (u.side a)) →
  L.w.live ((A i).slot a r) ∧ A.Earn v a (block u (u.phase a) r) (L.w.step ((A i).slot a r) (u.side a))

def Below (A B : L.Decoration) (k : ℕ) := ∀ i, L.w.rank i < k → A i = B i

variable {A} {B : L.Decoration} {k : ℕ} {i : X}

variable (A)

def candidate (i : X) (a : u.Ticket) (bin : ℕ) (j : X) :=
  L.along i (!(u.side a)) j ∧ A.Earn v a bin (L.w.step j (u.side a))

def pick (i : X) (a : u.Ticket) (bin : ℕ) := if h : ∃ j, A.candidate v i a bin j then h.choose else i

def plan (i : X) (sym : Symbol u) : L.Node i where
  slot a r := A.pick v i a (block u (u.phase a) r)
  valid a r := by
    unfold pick; split
    · rename_i h; exact .inr h.choose_spec.1
    · exact .inl rfl
  symbol := sym

end Legs.Decoration
end OAI.Geometry.Hirsch.Layer.Board
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Bins
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board

open Naming

namespace Legs.Decoration

variable {u : Dials} {X : Type} {L : Legs u X} (A : L.Decoration) (key : Bool → X) (p : ℕ)

def region (r : Radii u) := (A.active r).ball p (R u) (key false) ∪ (A.active r).ball p (R u) (key true)

def Calm (r : Radii u) := ∀ i ∈ A.region key p r, ∀ j ∈ A.region key p r, ∀ m,
  block u p m = block u p r → ¬A.Break m i j

variable {A key p} {r s : Radii u}

def Good (A : L.Decoration) (key : Bool → X) (r : Radii u) := ∀ p ≤ Naming.P u, A.Calm key p r

end Legs.Decoration
end OAI.Geometry.Hirsch.Layer.Board
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Frequency
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board.Legs.Decoration

open Naming

variable {u : Dials} {X : Type} {L : Legs u X} (A : L.Decoration) (key : Bool → X) (p : ℕ)

def failures := Finset.univ.filter fun r => ¬A.Calm key p r

end OAI.Geometry.Hirsch.Layer.Board.Legs.Decoration
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Occurrences
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer

namespace Law

variable {X Y : Type} [Fintype X] [Fintype Y]

def uniform (hx : 0 < Fintype.card X) : Law X where
  mass _ := (Fintype.card X : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [hx.ne']

end Law

namespace Board.Naming

variable (u : Dials)



abbrev Sample := Radii u × u.History u.h × Table (u.Cell (NodeName u))

theorem radii_pos : 0 < Fintype.card (Radii u) := by rw [Fintype.card_fin]; exact Npos u

theorem colors_pos : 0 < Fintype.card (u.History u.h) := by rw [u.card_history]; positivity

def law (v : u.Valid) : Law (Sample u) :=
  (Law.uniform (radii_pos u)).tensor ((Law.uniform (colors_pos u)).tensor v.coin.law)

end Board.Naming

namespace Board.Legs.Decoration

open Naming

variable {u : Dials} {X : Type} {L : Legs u X} (A : L.Decoration) (v : u.Valid) (z : Sample u)

def Pass (i : X) := ∃ Q : Network u (NodeName u),
  (A.active z.1).Agree Q (A.name z.1) (Naming.P u) (R u) i ∧ Q.passes v z.2.1 z.2.2 (A.name z.1 i)

def Occurs (i : X) := L.w.Middle i ∧ L.w.live i ∧
  (∀ a, Network.Enrolled u u.h z.2.1 a → A.Earn v a (block u (u.phase a) z.1) (L.w.step i (u.side a))) ∧
  ∀ d, A.Pass v z (L.w.step i d)

end Board.Legs.Decoration
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_LiftTrip
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board.Legs.Decoration

open Naming

variable {u : Dials} {X : Type} {L : Legs u X} (A : L.Decoration) (v : u.Valid) (z : Sample u)

def round : L.w.Round where
  mark i d := ∃ j, L.along i d j ∧ A.Occurs v z j
  middle := by
    rintro i d ⟨j,hj,_⟩
    exact ⟨(L.info _ _ _ hj).1,(L.info _ _ _ hj).2.1⟩
  jump i d j := L.along i d j ∧ j ≠ i
  localJump := by
    rintro i d j ⟨h,hn⟩
    obtain ⟨_,hl,_,he,_,hh⟩ := L.info _ _ _ h
    exact ⟨hl,he,hh.resolve_left hn⟩

variable {A v z} {Q : Network u (NodeName u)} {i : X} {d : Bool}

def Models (A : L.Decoration) (z : Sample u) (Q : Network u (NodeName u)) :=
  (A.active z.1).Agree Q (A.name z.1) (Naming.P u)

end OAI.Geometry.Hirsch.Layer.Board.Legs.Decoration
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Compressed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer

namespace Compression

def offset (width l : ℕ) := if width ∣ l then 0 else if width ∣ l+1 then 2 else 1

def code (width base l : ℕ) := 3*(l/width%base)+offset width l

theorem adjacent (width base l : ℕ) (hw : 3 ≤ width) (same : (l+1)/width/base = l/width/base) :
    (offset width l = 1 ∧ offset width (l+1) = 1) ∨ code width base l + 1 = code width base (l+1) := by
  have avoid : ∀ x y, 0 < y → y < width → width ∣ x → ¬width ∣ x+y := by
    intro x y hp hs hx he
    have hd : width ∣ y := by simpa using Nat.dvd_sub he hx
    exact hs.not_ge (Nat.le_of_dvd hp hd)
  by_cases hb : width ∣ l+1
  · have hn : ¬width ∣ l := fun hh => avoid l 1 (by omega) (by omega) hh hb
    have h₁ := Nat.mod_add_div ((l+1)/width) base
    have h₂ := Nat.mod_add_div (l/width) base
    rw [same] at h₁
    have h₃ := Nat.succ_div_of_dvd hb
    right; simp only [code,offset,ite_eq_left hb,ite_eq_right hn]; omega
  have h := Nat.succ_div_of_not_dvd hb
  by_cases ha : width ∣ l
  · have hn : ¬width ∣ l+1+1 := avoid l 2 (by omega) (by omega) ha
    right; simp [code,offset,h,hb,ha,hn]
  by_cases hc : width ∣ l+1+1
  · right; simp [code,offset,h,hb,ha,hc]
  · left; simp [offset,ha,hb,hc]

end Compression

namespace World

open Compression

variable {X : Type} {n : ℕ} (w : World X n) (width base : ℕ)

abbrev Compressed (X : Type) := X ⊕ (X × Bool)

def index (x : X) := w.block width x % base

def height : Compressed X → ℕ
  | .inl x => code width base (w.layer x)
  | .inr (x,d) => 3*w.index width base x + if d then 2 else 0

def rankPlus : Compressed X → ℕ
  | .inl x => w.rank x+1
  | .inr _ => 0

def awake : Compressed X → Prop
  | .inl x => ¬w.Blank width x ∨ w.live x ∧ ¬w.Blank (width*base) x
  | .inr _ => False

def finish (d : Bool) (x : X) : Compressed X :=
  if w.Blank width x then .inl x else if _h : w.live x then finish d (w.step x d) else .inr (x,d)
termination_by w.rank x
decreasing_by exact w.decrease _ _h _

def dest (i : Compressed X) (d : Bool) : Compressed X :=
  match i with
  | .inl x => if w.Blank width x then .inl (w.step x d) else w.finish width d x
  | .inr _ => i

theorem height_real (x : X) : w.height width base (.inl x) =
    3*w.index width base x + offset width (w.layer x) := rfl

theorem offset_mid (x : X) : offset width (w.layer x) = 1 ↔ ¬w.Blank width x := by
  unfold offset Blank; split_ifs <;> simp_all

theorem offset_small (x : X) : offset width (w.layer x) < 3 := by unfold offset; split_ifs <;> omega

theorem adj {x : X} (hw : 3 ≤ width) (hl : w.live x) (d : Bool)
    (hs : w.block (width*base) (w.step x d) = w.block (width*base) x)
    (hb : w.Blank width x ∨ w.Blank width (w.step x d)) :
    if d then w.height width base (.inl (w.step x d)) = w.height width base (.inl x)+1
    else w.height width base (.inl (w.step x d))+1 = w.height width base (.inl x) := by
  have hn : ¬(offset width (w.layer x) = 1 ∧ offset width (w.layer (w.step x d)) = 1) := by
    rw [w.offset_mid,w.offset_mid]; tauto
  simp only [block,← Nat.div_div_eq_div_mul] at hs
  cases d
  · have he := w.west _ hl
    have hh := adjacent width base (w.layer (w.step x false)) hw (by rw [he]; exact hs.symm)
    rw [he] at hh; exact hh.resolve_left (fun h => hn h.symm)
  · have he := w.east _ hl
    have hh := adjacent width base (w.layer x) hw (by rw [← he]; exact hs)
    rw [← he] at hh; exact (hh.resolve_left hn).symm

theorem finished (hw : 3 ≤ width) (d : Bool) : ∀ x, ¬w.Blank width x →
    w.height width base (w.finish width d x) = 3*w.index width base x + (if d then 2 else 0) ∧
      w.rankPlus (w.finish width d x) < w.rank x+1 := by
  apply w.induct
  intro x ih hn
  rw [finish,ite_eq_right hn]
  split
  swap
  · exact ⟨rfl,Nat.zero_lt_succ _⟩
  rename_i hl
  have hs := w.same_step hl hn d
  have hindex : w.index width base (w.step x d) = w.index width base x := congrArg (· % base) hs
  have hdec := w.decrease _ hl d
  by_cases hb : w.Blank width (w.step x d)
  · rw [finish,ite_eq_left hb]
    have h := w.adj width base hw hl d (by simp only [parent,hs]) (.inr hb)
    rw [w.height_real width base x,(w.offset_mid width x).mpr hn] at h
    refine ⟨?_,Nat.succ_lt_succ hdec⟩
    cases d <;> simp only [Bool.false_eq_true,↓reduceIte] at * <;> omega
  obtain ⟨he,ht⟩ := ih hl d hb
  exact ⟨by rw [he,hindex],ht.trans (Nat.succ_lt_succ hdec)⟩

theorem destination (hw : 3 ≤ width) (i : Compressed X) (hl : w.awake width base i) (d : Bool) :
    (if d then w.height width base (w.dest width i d) = w.height width base i + 1
      else w.height width base (w.dest width i d)+1 = w.height width base i) ∧
    w.rankPlus (w.dest width i d) < w.rankPlus i := by
  rcases i with x | t
  swap
  · exact hl.elim
  by_cases hb : w.Blank width x
  · obtain ⟨hl,hn⟩ := hl.resolve_left (not_not.mpr hb)
    rw [dest,ite_eq_left hb]
    exact ⟨w.adj width base hw hl d (w.same_step hl hn d) (.inl hb),Nat.succ_lt_succ (w.decrease _ hl d)⟩
  rw [dest,ite_eq_right hb]
  obtain ⟨he,ht⟩ := w.finished width base hw d x hb
  refine ⟨?_,ht⟩
  rw [he,w.height_real,(w.offset_mid width x).mpr hb]
  cases d <;> simp

def board (hw : 3 ≤ width) (hb : 0 < base) : Board (Compressed X) base where
  layer := w.height width base
  live := w.awake width base
  rank := w.rankPlus
  step := w.dest width
  bound := by
    rintro (x | ⟨x,d⟩)
    · rw [height_real]; have := w.offset_small width x; have : w.index width base x < base := Nat.mod_lt _ hb; omega
    · have : w.index width base x < base := Nat.mod_lt _ hb
      simp only [height]; split <;> omega
  west i hl := (w.destination width base hw i hl false).1
  east i hl := (w.destination width base hw i hl true).1
  decrease i hl d := (w.destination width base hw i hl d).2

end World
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.Geometry.Hirsch.Layer.World

open Board

variable {X : Type} {n : ℕ} (w : World X n) (width : ℕ)

inductive Leg (d : Bool) : X → X → Prop
  | here {x} (hm : ¬w.Blank width x) : Leg d x x
  | go {x y} (hm : ¬w.Blank width x) (hl : w.live x) (ht : Leg d (w.step x d) y) : Leg d x y

variable {w width} {x y : X} {d : Bool}

theorem Leg.info (h : w.Leg width d x y) : ¬w.Blank width x ∧ ¬w.Blank width y ∧
    w.block width y = w.block width x ∧ w.finish width d y = w.finish width d x ∧
    (y = x ∨ w.rank y < w.rank x) := by
  induction h with
  | here hm => exact ⟨hm,hm,rfl,rfl,.inl rfl⟩
  | go hm hl ht ih =>
    obtain ⟨_,hy,hb,he,hr⟩ := ih
    refine ⟨hm,hy,hb.trans (w.same_step hl hm d),?_,.inr ?_⟩
    · exact he.trans (by conv_rhs => rw [finish,ite_eq_right hm,dite_eq_left hl])
    · exact (hr.elim (fun h => (congrArg w.rank h).le) LT.lt.le).trans_lt (w.decrease _ hl d)

variable (w width) (base : ℕ) (hw : 3 ≤ width) (hb : 0 < base)

theorem mid_real (x : X) : (w.board width base hw hb).Middle (.inl x) ↔ ¬w.Blank width x := by
  change w.height width base (.inl x)%3 = 1 ↔ _
  rw [w.height_real,← w.offset_mid]
  have := w.offset_small width x; omega

def along : Compressed X → Bool → Compressed X → Prop
  | .inl x,d,.inl y => w.Leg width d x y
  | _,_,_ => False

variable {u : Dials}

def legs (v : u.Valid) (hw : 3 ≤ width) : Board.Legs u (Compressed X) where
  w := w.board width (u.a^u.h) hw (pow_pos (lt_of_lt_of_le (by decide : 0 < 2) v.base) _)
  along := w.along width
  info := by
    rintro (x | x) d (y | y) h <;> try exact h.elim
    obtain ⟨hx,hy,he,hf,hr⟩ := Leg.info h
    refine ⟨(w.mid_real ..).mpr hx,.inl hx,.inl hy,?_,?_,?_⟩
    · change w.height width (u.a^u.h) (.inl y) = w.height width (u.a^u.h) (.inl x)
      rw [height_real,height_real,(w.offset_mid _ _).mpr hx,(w.offset_mid _ _).mpr hy]
      simp only [index,he]
    · simpa only [board,dest,ite_eq_right hx,ite_eq_right hy] using hf
    · exact hr.imp (congrArg Sum.inl) Nat.succ_lt_succ

def Allowed (occ : X → Prop) (par site : ℕ) (i : X) :=
  w.block (width*base) i = par ∧ (occ i → w.index width base i = site)

def Stop (i : X) := ¬w.live i ∨ w.Blank (width*base) i

def Resume (occ : X → Prop) (par site : ℕ) (d : Bool) (k : ℕ) : Compressed X → Prop
  | .inl i => w.block (width*base) i = par →
      w.Walk (w.Allowed width base occ par site) (w.Stop width base) i d k
  | .inr _ => True

def Permitted (occ : X → Prop) (site : ℕ) (d : Bool) (x : X) :=
  ∀ y, w.Leg width d x y → occ y → w.index width base y = site

end OAI.Geometry.Hirsch.Layer.World
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Potential
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.World

open Board Naming

variable {X : Type} {n : ℕ} {u : Dials} {v : u.Valid} {w : World X n} {width : ℕ} {hw : 3 ≤ width}
  (A : (w.legs width v hw).Decoration) (z : Sample u)

def occurs (x : X) := A.Occurs v z (.inl x)

def turns (u : Dials) := Board.Network.size u*(1+(u.D u.h).step)

end OAI.Geometry.Hirsch.Layer.World
end
end


