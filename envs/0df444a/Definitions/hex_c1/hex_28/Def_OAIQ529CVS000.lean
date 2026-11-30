-- Prove2me | Definitions.hex_c1.hex_28.Def_OAIQ529CVS000
-- name    : OAIQ529CVS000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T18:21:22.086161+00:00
-- url     : https://prove2.me/theorems/c128045f-c3a6-5cc7-ad2e-2f949319e552
-- title:
--   Definitions bundle OAIQ529CVS000 of the split of OpenAI, Integral points on character varieties of curves
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams`, carved from OpenAI's openai/math development (OpenAI, *Integral points on character varieties of curves*, OpenAI Math Release, September 25, 2026, result family 27, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 107 declarations of OpenAI's Lean: 55 definitions, 5 instances and 47 theorems. The definitions and types are `OAI.IntegralCharacterVarieties.MatrixIso.GradeDiagonal`, `OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.firstChild`, `OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.firstColumns`, `OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.firstFrame`, `OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.interiorChild`, `OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.lastChild`, `OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.lastColumns`, `OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.lastFrame`, `OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.mirrorAlignedFrame`, `OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.mirrorFirstFrame`, `OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.mirrorInteriorChild`, `OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.mirrorLastFrame`, `OAI.IntegralCharacterVarieties.NamedBandGrades.cutInnerLinear`, `OAI.IntegralCharacterVarieties.NamedBandGrades.gradeCoordinates`, `OAI.IntegralCharacterVarieties.NamedBandGrades.sumGrades`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.BandGraft.NegativeBranch`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.BandGraft.PositiveBranch`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.BandGraft.bandValues`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.BandGraft.branchMinus`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.BandGraft.branchNegMinus`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.BandGraft.branchNegPlus`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.BandGraft.branchPlus`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.BandGraft.originalValue`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData.atom`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData.seamColumns`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.afterGrade`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.beforeGrade`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.columnCongr`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.instFintypeColumnsBranch_2`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.parentCongr`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.OrderedWalk.Fresh`, `OAI.IntegralCharacterVarieties.SameCoordinateFlag`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.CutColumnCoordinatesAligned`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.CutInheritedChildLabels`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.CutInheritedColumnValues`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.CutInheritedFrameCoordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.CutInheritedSeamColumnCoordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.CutInheritedSeamGrades`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.CutPortAttached`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.CutPortsAdjacent` and 15 more.
--
--   **Sources.** They come from these modules of lean/OAI/AlgebraicGeometry, in whole or in part: `CharacterVarieties_Cutting_AtomicFrames`, `CharacterVarieties_Cutting_FreshGallery`, `CharacterVarieties_Cutting_GraftValues`, `CharacterVarieties_Cutting_Grafting`, `CharacterVarieties_Foundation_BoundaryFrames`, `CharacterVarieties_Foundation_Flags`, `CharacterVarieties_Foundation_SplitFlags`, `CharacterVarieties_Frames_BandBases`, `CharacterVarieties_Frames_BandGauges`, `CharacterVarieties_Frames_Endpoints`, `CharacterVarieties_Frames_FramedFlags`, `CharacterVarieties_Frames_GradeMaps`, `CharacterVarieties_Frames_InheritedFrames`, `CharacterVarieties_Frames_InheritedSeams`, `CharacterVarieties_Frames_LocalFrames`, `CharacterVarieties_Frames_MirrorCoordinates`, `CharacterVarieties_Frames_NamedSeams`, `CharacterVarieties_Frames_PortCoordinates`, `CharacterVarieties_Frames_ShortCoordinates`, `CharacterVarieties_Seams_InternalSeams`.
--
--   **Imports.** It imports the published bundles `Def_OAICharVarSeams000`, `Def_OAICharVarSeams005`, `Def_OAICharVarSeams006` and `Def_OAICharVarSeams007`.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ529CVS003`, `OAIQ529CVS004`, `OAIQ529CVS005`, `OAIQ529CVS006`, `OAIQ529CVS007`, `OAIQ529CVS008`, `OAIQ529CVS009` and `OAIQ529CVS019`; the statements `OAI.IntegralCharacterVarieties.MatrixIso.cutInnerUnit_linear`, `OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.firstFrame_holds`, `OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.transverse_frame_seam`, `OAI.IntegralCharacterVarieties.NamedBandGrades.cut_short_last`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutInheritedSeamColumns_coordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutInheritedSeamColumns_grade` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedCutSeed_namedSeam`; the proofs of `OAI.IntegralCharacterVarieties.MatrixIso.cutInnerUnit_linear`, `OAI.IntegralCharacterVarieties.MatrixIso.sameFramedFlag_of_matching_coordinates`, `OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.firstFrame_holds`, `OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.transverse_frame_seam`, `OAI.IntegralCharacterVarieties.NamedBandGrades.cut_short_last`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutInheritedSeamColumns_coordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutInheritedSeamColumns_grade`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.frameValues_coordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.port_coordinates_blockIndex` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedCutSeed_namedSeam`.
-- source:
--   OpenAI, Integral points on character varieties of curves, OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 27; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Integral-points-on-character-varieties-of-curves-September-25-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/AlgebraicGeometry at commit 3344da5

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.List
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Bool
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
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
import Mathlib.Order.ModularLattice
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_09.hex_a4.Def_OAICharVarSeams000
import Definitions.hex_0a.hex_32.Def_OAICharVarSeams005
import Definitions.hex_0d.hex_ec.Def_OAICharVarSeams006
import Definitions.hex_b5.hex_e7.Def_OAICharVarSeams007

section
-- module Solutions.OAIQ529_CVS.Compat
attribute [-simp] _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.bandCut_fin_transport
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem dite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : c) :
    dite c a b = a h := dif_pos h
theorem dite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : ¬c) :
    dite c a b = b h := dif_neg h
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
end OAIVecTail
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
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Foundation_Flags
attribute [-simp] _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.bandCut_fin_transport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Split flags and their matrix equations, following *Integral points on character varieties of curves*. -/

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties
open scoped Classical Matrix

def filteredMatrixStabilizer {R : Type*} [CommRing R] {α β : Type*}
    (a : α → ℕ) (b : β → ℕ) : Submodule R (Matrix α β R) where
  carrier := {M | ∀ i j, b j ≤ a i → M i j=0}
  zero_mem' _ _ _ := rfl
  add_mem' hM hN i j h := by simp [hM i j h,hN i j h]
  smul_mem' r M hM i j h := by simp [hM i j h]


end IntegralCharacterVarieties
namespace IntegralCharacterVarieties
open scoped Classical
variable {R : Type*} [CommRing R] {α : Type*} (a : α → ℕ)

/-- Equality of parallel identified flags in a fixed split basis: not only preservation of dimensions, but equality of each submodule and each induced coordinate projection on the named grade. -/
def SameCoordinateFlag (e : (α → R) ≃ₗ[R] (α → R)) : Prop :=
  (∀ k, (coordinatePrefix R a k).map e.toLinearMap=coordinatePrefix R a k) ∧
  ∀ k v, v ∈ coordinatePrefix R a (k+1) →
    coordinateGrade R a k (e v)=coordinateGrade R a k v

end IntegralCharacterVarieties
open scoped Classical Matrix

end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Cutting_FreshGallery
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Ranked galleries with fresh parents

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical

variable {F : Type} {N : ℕ} {r : F → ℕ}

namespace OrderedWalk
variable {a b c : List (Option F)}
/-- Genuine secondary-name witnesses at every vertex of the walk. -/
def Fresh (w : OrderedWalk none a b) : Prop :=
  ∀ j, ∃ d : (w.vertex j).kind.SecondaryNames F,
    (w.vertex j).decoration = (w.vertex j).kind.freshDecoration d

end OrderedWalk

end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Cutting_AtomicFrames
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Frames from labeled atoms

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
namespace AtomicData
variable {k : Kind} {A : Type*} (D : AtomicData k A)

variable [Fintype A]

def atom (z : (p : k.table.Port) × Option (k.table.Child p)) (i : Fin (D.rank z)) : A :=
  ((D.enum z).symm i).val

end AtomicData
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Cutting_Grafting
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Doubled bands and grafts of ordered whole-port assemblies.

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
open VertexTable

namespace BandGraft
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
    (B : RealizedBand (A.facet ⟨q,none⟩) (A.seamChildren q) (A.seamChildren q))
lemma originalSide_color (v : Fin (B.length+1)) :
    (A.graftBand q B).facet (originalSide A q B v)=A.facet ⟨q,none⟩ := B.parent_input v
end BandGraft
end IntegralCharacterVarieties.OccurrenceIncidence

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Foundation_SplitFlags
attribute [-simp] _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.attach_portAt _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.bandCut_fin_transport _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.portAt_arity _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.portAt_signature _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_minus_mirror _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_minus_original _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_minus_short _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_plus_mirror _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_plus_original _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_plus_short _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortWiring.sum_wire_left _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortWiring.sum_wire_right _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Decoration.map_children _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Decoration.map_portColor _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Decoration.mirror_color _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Decoration.mirror_signature _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.mirror_arity _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.mirror_endpoint _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.mirror_mirror _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.doubleAssembly_color _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.doubleSignature_left _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.doubleSignature_right _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.graftPerm_apply _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.mirrorPortAt_arity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks
open scoped Classical Matrix
variable {R : Type*} [CommRing R] {a b c : ℕ}
  (d : LocalRanks (.splitting a b c false))
local instance instFintypeColumnsBefore_2_rc71f0c_1 : Fintype (d.Columns .before) := d.fintypeColumns .before
local instance instFintypeColumnsAfter_2_rc71f0c_1 : Fintype (d.Columns .after) := d.fintypeColumns .after
local instance instFintypeColumnsBranch_2 : Fintype (d.Columns .branch) := d.fintypeColumns .branch

variable (w : MatrixIso R (d.Columns .branch) (d.Parent .branch))

/-- Source-order grades, not an arbitrary enumeration. -/
def beforeGrade (z : d.Columns .before) : ℕ :=
  ((Kind.splitting a b c false).childEnumeration .before z.1).val
def afterGrade (z : d.Columns .after) : ℕ :=
  ((Kind.splitting a b c false).childEnumeration .after z.1).val

@[simp] theorem beforeGrade_prefix (z : d.SplitA false) :
    d.beforeGrade ⟨.inl z.1,z.2⟩=z.1.val := rfl
@[simp] theorem beforeGrade_middle (z : d.SplitW) :
    d.beforeGrade ⟨.inr (.inl ()),z⟩=a := by
  change a+((_:Fin 1).val) = a
  omega
@[simp] theorem beforeGrade_suffix (z : d.SplitC false) :
    d.beforeGrade ⟨.inr (.inr z.1),z.2⟩=a+1+z.1.val := by
  change a+(1+z.1.val)=_
  omega
@[simp] theorem afterGrade_prefix (z : d.SplitA true) :
    d.afterGrade ⟨.inl z.1,z.2⟩=z.1.val := rfl
@[simp] theorem afterGrade_middle (z : d.SplitB) :
    d.afterGrade ⟨.inr (.inl z.1),z.2⟩=a+z.1.val := rfl
@[simp] theorem afterGrade_suffix (z : d.SplitC true) :
    d.afterGrade ⟨.inr (.inr z.1),z.2⟩=a+b+z.1.val := by
  change a+(b+z.1.val)=_
  omega


end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks

end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Foundation_BoundaryFrames
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R : Type*} [CommRing R]
variable {α β : Type*} [Fintype α] [Fintype β]

/-- Change of bases on the named graded fibers. -/
def GradeDiagonal (a : α → ℕ) (M : Matrix α α R) : Prop :=
  ∀ i j, a i≠a j → M i j=0

end IntegralCharacterVarieties.MatrixIso

end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Cutting_GraftValues
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Transport values on the old and inserted sides of an inverse-band graft.

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
open scoped Classical Matrix
open VertexTable SurfacePresentation.Diagram
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]
    (A : PortAssembly F S V arity) (q : S)
    (B : RealizedBand (A.facet ⟨q,none⟩) (A.seamChildren q) (A.seamChildren q))
variable (rank : F → ℕ)
    (old : (s : Side S arity) → FacetUnit (R:=R) rank (A.facet s))
    (short : Bool → (i : Option (Fin (arity q))) → FacetUnit (R:=R) rank (A.facet ⟨q,i⟩))

def bandValues := graftSideValues A B.doublePatch (doubleDecoration B.decoration) q
    (B.patch.double_signatureMatch B.decoration B.patch_signatureMatch B.shortFirst B.shortLast)
    (fun i => by rw [B.double_signature_plus]; cases i <;> rfl)
    (fun i => by rw [B.double_signature_minus]; cases i <;> rfl) rank old short

def originalValue (v : Fin (B.length+1)) :=
  rebaseUnit (congrArg rank (originalSide_color A q B v))
    (bandValues A q B rank old short (originalSide A q B v))

end IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_GradeMaps
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades
open scoped Classical
variable {R V α β : Type*} [CommRing R] [AddCommGroup V] [Module R V]

def gradeCoordinates (a : α → ℕ) :
    (α → R) ≃ₗ[R] ((k : ℕ) → {i // a i=k} → R) where
  toFun v k i := v i.val
  invFun w i := w (a i) ⟨i,rfl⟩
  left_inv w := rfl
  right_inv w := by
    funext k i
    rcases i with ⟨i,hi⟩
    subst k
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sumGrades (a : α → ℕ) (b : β → ℕ)
    (q : (k : ℕ) → ({i // a i=k} → R) ≃ₗ[R] ({i // b i=k} → R)) :
    (α → R) ≃ₗ[R] (β → R) :=
  (gradeCoordinates a).trans ((LinearEquiv.piCongrRight q).trans (gradeCoordinates b).symm)

end IntegralCharacterVarieties.NamedBandGrades
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_BandBases
attribute [-simp] _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.bandCut_fin_transport _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortWiring.sum_wire_left _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortWiring.sum_wire_right _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.graftPerm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {A : Type*} {k : Kind}
namespace AtomicData
variable (D : AtomicData k A)
@[simp] lemma mirror_atoms (z) : D.mirror.atoms (k.mirrorEnd z)=D.atoms z := by
  simp only [mirror,Equiv.symm_apply_apply]
end AtomicData
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_BandGauges
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData
open scoped Classical
variable {A : Type} [Fintype A] {k l : Kind} (D : AtomicData k A) (E : AtomicData l A)

lemma rank_of_atoms {z w} (h : D.atoms z=E.atoms w) : D.rank z=E.rank w :=
  congrArg (fun s : Set A => Fintype.card {a // a∈s}) h

def seamColumns (p : k.table.Port) (q : l.table.Port)
    (c : k.table.Child p ≃ l.table.Child q)
    (hc : ∀ a,D.atoms ⟨p,some a⟩=E.atoms ⟨q,some (c a)⟩) :
    D.localRanks.Columns p ≃ E.localRanks.Columns q :=
  Equiv.sigmaCongr c (fun a => finCongr (D.rank_of_atoms E (hc a)))

end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData
end

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
open scoped Classical
open TwoFlagBand OccurrenceIncidence VertexTable
variable {K : Type} [Field K] {n r : ℕ} {s : Fin n → ℕ}
    {f h : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K)}
    (w : IdentifiedBand s f h)

def interiorChild (j : Fin w.shape.atomicBand.length) :
    (w.shape.atomicBand.kind j.castSucc).table.Child (w.shape.atomicBand.kind j.castSucc).output ≃
      (w.shape.atomicBand.kind j.succ).table.Child (w.shape.atomicBand.kind j.succ).input :=
  ((w.shape.atomicBand.kind j.castSucc).childEnumeration _).trans
    ((finCongr (w.shape.atomicBand.arity_match j)).trans
      ((w.shape.atomicBand.kind j.succ).childEnumeration _).symm)

lemma interior_parent (j : Fin w.shape.atomicBand.length) :
    (w.shape.atomicBand.decoration j.castSucc).color
      ⟨(w.shape.atomicBand.kind j.castSucc).output,none⟩=
    (w.shape.atomicBand.decoration j.succ).color
      ⟨(w.shape.atomicBand.kind j.succ).input,none⟩ :=
  w.shape.atomicBand.color_match j none

lemma interior_child (j : Fin w.shape.atomicBand.length) (a) :
    (w.shape.atomicBand.decoration j.castSucc).color
      ⟨(w.shape.atomicBand.kind j.castSucc).output,some a⟩=
    (w.shape.atomicBand.decoration j.succ).color
      ⟨(w.shape.atomicBand.kind j.succ).input,some (w.interiorChild j a)⟩ := by
  have hh := w.shape.atomicBand.color_match j
    (some ((w.shape.atomicBand.kind j.castSucc).childEnumeration _ a))
  rw [Decoration.portColor_child] at hh
  exact hh

end IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_Endpoints
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
open scoped Classical
open TwoFlagBand OccurrenceIncidence VertexTable
variable {K : Type} [Field K] {n r : ℕ} {s : Fin n → ℕ}
    {f h : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K)}
    (w : IdentifiedBand s f h)

lemma firstArity : (w.shape.atomicBand.kind 0).arity (w.shape.atomicBand.kind 0).input=n := by
  have hh := congrArg List.length w.shape.atomicBand.input_children
  simpa only [Decoration.children_length,List.length_map,List.length_ofFn] using hh

def firstChild : (w.shape.atomicBand.kind 0).table.Child (w.shape.atomicBand.kind 0).input ≃ Fin n :=
  ((w.shape.atomicBand.kind 0).childEnumeration _).trans (finCongr w.firstArity)

lemma firstChild_color (c) : (w.shape.atomicBand.decoration 0).color
    ⟨(w.shape.atomicBand.kind 0).input,some c⟩=some (.row (w.firstChild c)) := by
  let i := ((w.shape.atomicBand.kind 0).childEnumeration _ c)
  have hh := congrArg (fun l : List (Option (Secondary n n)) => l[i.val]?)
    w.shape.atomicBand.input_children
  have hi : i.val<n := i.isLt.trans_eq w.firstArity
  simp only [Decoration.children,List.map_ofFn,List.getElem?_ofFn,dite_eq_left i.isLt,dite_eq_left hi] at hh
  exact (Decoration.portColor_child _ _ c).symm.trans (Option.some.inj hh)

lemma firstParent_rank : (w.shape.vertexAtoms 0).rank ⟨(w.shape.atomicBand.kind 0).input,none⟩=r := by
  exact (w.shape.vertexAtoms_rank 0 _).trans
    (congrArg (freshRank r w.shape.secondaryRank) w.shape.atomicBand.input_parent)

lemma firstChild_rank (c) : (w.shape.vertexAtoms 0).rank
    ⟨(w.shape.atomicBand.kind 0).input,some c⟩=s (w.firstChild c) :=
  (w.shape.vertexAtoms_rank 0 _).trans
    ((congrArg (freshRank r w.shape.secondaryRank) (w.firstChild_color c)).trans
      (w.rowRanks (w.firstChild c)).symm)

def firstColumns : (w.shape.vertexAtoms 0).localRanks.Columns (w.shape.atomicBand.kind 0).input ≃
    ((i : Fin n) × Fin (s i)) :=
  Equiv.sigmaCongr w.firstChild (fun c => finCongr (w.firstChild_rank c))

def firstFrame : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K) :=
  ((w.vertexFrames 0 (w.shape.atomicBand.kind 0).input).reindex
    w.firstColumns.symm (finCongr w.firstParent_rank).symm).linearEquiv

end IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
end

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
open scoped Classical
open TwoFlagBand OccurrenceIncidence VertexTable
variable {K : Type} [Field K] {n r : ℕ} {s : Fin n → ℕ}
    {f h : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K)}
    (w : IdentifiedBand s f h)
lemma lastArity : (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).arity (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output=n := by
  have hh := congrArg List.length w.shape.atomicBand.output_children
  simpa only [Decoration.children_length,List.length_map,List.length_ofFn] using hh

def lastChild : (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).table.Child (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output ≃ Fin n :=
  ((w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).childEnumeration _).trans (finCongr w.lastArity)

lemma lastChild_color (c) : (w.shape.atomicBand.decoration (Fin.last w.shape.atomicBand.length)).color
    ⟨(w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output,some c⟩=some (.col (w.lastChild c)) := by
  let i := ((w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).childEnumeration _ c)
  have hh := congrArg (fun l : List (Option (Secondary n n)) => l[i.val]?)
    w.shape.atomicBand.output_children
  have hi : i.val<n := i.isLt.trans_eq w.lastArity
  simp only [Decoration.children,List.map_ofFn,List.getElem?_ofFn,dite_eq_left i.isLt,dite_eq_left hi] at hh
  exact (Decoration.portColor_child _ _ c).symm.trans (Option.some.inj hh)

lemma lastParent_rank : (w.shape.vertexAtoms (Fin.last w.shape.atomicBand.length)).rank ⟨(w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output,none⟩=r := by
  exact (w.shape.vertexAtoms_rank (Fin.last w.shape.atomicBand.length) _).trans
    (congrArg (freshRank r w.shape.secondaryRank) w.shape.atomicBand.output_parent)

lemma lastChild_rank (c) : (w.shape.vertexAtoms (Fin.last w.shape.atomicBand.length)).rank
    ⟨(w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output,some c⟩=s (w.lastChild c) :=
  (w.shape.vertexAtoms_rank (Fin.last w.shape.atomicBand.length) _).trans
    ((congrArg (freshRank r w.shape.secondaryRank) (w.lastChild_color c)).trans
      (w.colRanks (w.lastChild c)).symm)

def lastColumns : (w.shape.vertexAtoms (Fin.last w.shape.atomicBand.length)).localRanks.Columns (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output ≃
    ((i : Fin n) × Fin (s i)) :=
  Equiv.sigmaCongr w.lastChild (fun c => finCongr (w.lastChild_rank c))

def lastFrame : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K) :=
  ((w.vertexFrames (Fin.last w.shape.atomicBand.length) (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output).reindex
    w.lastColumns.symm (finCongr w.lastParent_rank).symm).linearEquiv

end IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_NamedSeams
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence MatrixExpression HomTransport
variable {F S V K R : Type} {arity : S → ℕ} [Field K] [CommRing R]
    (D : Diagram F S V arity) (q : S)
variable (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) K)ˣ)

def namedChildInverse := (MatrixIso.block (fun i : Fin (arity q) =>
  (MatrixIso.unit (g (.side ⟨q,some i⟩))⁻¹))).linearEquiv

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_FramedFlags
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression
variable {F S V : Type} {arity : S → ℕ} (D : Diagram F S V arity)
def portNamedColumns (p : LocalPort V D.ports.kind) :
    ((i : Fin (arity (D.ports.attach p).1)) × Fin (D.childDim (D.ports.attach p).1 i)) ≃
      (D.vertexRanks p.1).Columns p.2 :=
  (Equiv.sigmaCongr (D.ports.childEquiv p) (fun _ => Equiv.refl _)).symm

def portChildMatch (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1) :
    (D.ports.kind p.1).table.Child p.2 ≃ (D.ports.kind u.1).table.Child u.2 :=
  (D.ports.childEquiv p).trans ((finCongr (congrArg arity h)).trans (D.ports.childEquiv u).symm)
lemma portParentRank_match (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1) :
    (D.vertexRanks p.1).rank p.2 none=(D.vertexRanks u.1).rank u.2 none :=
  congrArg (fun s=>D.rank (D.ports.facet ⟨s,none⟩)) h
lemma side_child_congr {s t : S} (h : s=t) (i : Fin (arity s)) :
    (⟨s,some i⟩ : Side S arity)=⟨t,some (finCongr (congrArg arity h) i)⟩ := by
  subst t
  rfl
lemma portChildRank_match (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1) (c) :
    (D.vertexRanks p.1).rank p.2 (some c)=
      (D.vertexRanks u.1).rank u.2 (some (D.portChildMatch p u h c)) := by
  change D.rank (D.ports.facet ⟨(D.ports.attach p).1,some ((D.ports.childEquiv p) c)⟩)=
    D.rank (D.ports.facet ⟨(D.ports.attach u).1,some ((D.ports.childEquiv u)
      ((D.ports.childEquiv u).symm (finCongr (congrArg arity h) ((D.ports.childEquiv p) c))))⟩)
  rw [Equiv.apply_symm_apply]
  exact congrArg (fun s=>D.rank (D.ports.facet s)) (side_child_congr h _)
def portColumnMatch (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1) :
    (D.vertexRanks p.1).Columns p.2 ≃ (D.vertexRanks u.1).Columns u.2 :=
  Equiv.sigmaCongr (D.portChildMatch p u h) (fun c=>finCongr (D.portChildRank_match p u h c))
def portParentMatch (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1) :
    (D.vertexRanks p.1).Parent p.2 ≃ (D.vertexRanks u.1).Parent u.2 :=
  finCongr (D.portParentRank_match p u h)
def namedColumnsMatch {s t : S} (h : s=t) :
    ((i : Fin (arity s)) × Fin (D.childDim s i)) ≃
      ((i : Fin (arity t)) × Fin (D.childDim t i)) :=
  Equiv.sigmaCongr (finCongr (congrArg arity h)) (fun i=>
    finCongr (congrArg (fun a=>D.rank (D.ports.facet a)) (side_child_congr h i)))
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section

namespace IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
open scoped Classical
open TwoFlagBand OccurrenceIncidence VertexTable
variable {K : Type} [Field K] {n r : ℕ} {s : Fin n → ℕ}
    {f h : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K)}
    (w : IdentifiedBand s f h)

/-- The mirror frame in the coordinate labels of the original port. -/
def mirrorAlignedFrame (T : MatrixIso K (Fin r) (Fin r))
    (v : Fin (w.shape.atomicBand.length+1)) (p : (w.shape.atomicBand.kind v).table.Port) :=
  (w.mirrorVertexFrames T v ((w.shape.atomicBand.kind v).mirrorPort p)).reindex
    ((w.shape.vertexAtoms v).seamColumns (w.shape.vertexAtoms v).mirror p
      ((w.shape.atomicBand.kind v).mirrorPort p) ((w.shape.atomicBand.kind v).mirrorChild p)
      (fun a => ((w.shape.vertexAtoms v).mirror_atoms ⟨p,some a⟩).symm))
    (finCongr ((w.shape.vertexAtoms v).rank_of_atoms (w.shape.vertexAtoms v).mirror
      ((w.shape.vertexAtoms v).mirror_atoms ⟨p,none⟩).symm))

def mirrorFirstFrame (T : MatrixIso K (Fin r) (Fin r)) :=
  ((w.mirrorAlignedFrame T 0 (w.shape.atomicBand.kind 0).input).reindex
    w.firstColumns.symm (finCongr w.firstParent_rank).symm).linearEquiv

def mirrorLastFrame (T : MatrixIso K (Fin r) (Fin r)) :=
  ((w.mirrorAlignedFrame T (Fin.last w.shape.atomicBand.length)
    (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output).reindex
    w.lastColumns.symm (finCongr w.lastParent_rank).symm).linearEquiv

end IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
end

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades
open scoped Classical
variable {K : Type} [Field K] {n r : ℕ} (s : Fin n → ℕ)
variable (f g : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K))
    (P J : (Fin r → K) ≃ₗ[K] (Fin r → K))
    (T : MatrixIso K (Fin r) (Fin r))
    (U : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (((i : Fin n) × Fin (s i)) → K))
variable (w : IdentifiedBand s f ((f.trans P).trans J.symm))

/-- The inner boundary is the inverse-cut word T⁻¹ J⁻¹ P T. -/
def cutInnerLinear : (Fin r → K) ≃ₗ[K] (Fin r → K) :=
  ((T.linearEquiv.trans P).trans J.symm).trans T.symm.linearEquiv

end IntegralCharacterVarieties.NamedBandGrades
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_LocalFrames
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks
open scoped Classical Matrix
variable {R : Type} [CommRing R] {k : Kind} {d e : LocalRanks k}
def columnCongr (h : d=e) (p : k.table.Port) : d.Columns p ≃ e.Columns p :=
  Equiv.sigmaCongr (Equiv.refl _) (fun c => finCongr (congrArg (fun z : LocalRanks k => z.rank p (some c)) h))
def parentCongr (h : d=e) (p : k.table.Port) : d.Parent p ≃ e.Parent p :=
  finCongr (congrArg (fun z : LocalRanks k => z.rank p none) h)
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_PortCoordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI



noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence MatrixExpression NamedBandGrades VertexTable
variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {f h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) f h)
local notation "C" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks
local notation "B" => D.ports.refinedBandForSeam q w.shape
local notation "A" => D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)
local notation "W" => BandGraft.wiring (A) q (B)

/-- A port of the cut diagram is attached to a specified seam end. -/
def CutPortAttached (p : LocalPort _ (BandGraft.kind (A) q (B)))
    (e : (W).Seam × Bool) : Prop :=
  (C).ports.attach p=e

/-- Two ports of the cut diagram meet the same seam. -/
def CutPortsAdjacent (p u : LocalPort _ (BandGraft.kind (A) q (B))) : Prop :=
  ((C).ports.attach p).1=((C).ports.attach u).1
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
open scoped Classical
open TwoFlagBand OccurrenceIncidence VertexTable
variable {K : Type} [Field K] {n r : ℕ} {s : Fin n → ℕ}
    {f h : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K)}
    (w : IdentifiedBand s f h)

def mirrorInteriorChild (j : Fin w.shape.atomicBand.length) :
    (w.shape.atomicBand.kind j.castSucc).mirror.table.Child
      ((w.shape.atomicBand.kind j.castSucc).mirrorPort (w.shape.atomicBand.kind j.castSucc).output) ≃
    (w.shape.atomicBand.kind j.succ).mirror.table.Child
      ((w.shape.atomicBand.kind j.succ).mirrorPort (w.shape.atomicBand.kind j.succ).input) :=
  ((w.shape.atomicBand.kind j.castSucc).mirrorChild _).symm.trans
    ((w.interiorChild j).trans ((w.shape.atomicBand.kind j.succ).mirrorChild _))

lemma mirror_interior_parent (j : Fin w.shape.atomicBand.length) :
    ((w.shape.atomicBand.decoration j.castSucc).mirror).color
      ⟨(w.shape.atomicBand.kind j.castSucc).mirrorPort (w.shape.atomicBand.kind j.castSucc).output,none⟩=
    ((w.shape.atomicBand.decoration j.succ).mirror).color
      ⟨(w.shape.atomicBand.kind j.succ).mirrorPort (w.shape.atomicBand.kind j.succ).input,none⟩ := by
  exact ((w.shape.atomicBand.decoration j.castSucc).mirror_color
    ⟨(w.shape.atomicBand.kind j.castSucc).output,none⟩).trans
      ((w.interior_parent j).trans
        ((w.shape.atomicBand.decoration j.succ).mirror_color
          ⟨(w.shape.atomicBand.kind j.succ).input,none⟩).symm)

lemma mirror_interior_child (j : Fin w.shape.atomicBand.length) (a) :
    ((w.shape.atomicBand.decoration j.castSucc).mirror).color
      ⟨(w.shape.atomicBand.kind j.castSucc).mirrorPort (w.shape.atomicBand.kind j.castSucc).output,some a⟩=
    ((w.shape.atomicBand.decoration j.succ).mirror).color
      ⟨(w.shape.atomicBand.kind j.succ).mirrorPort (w.shape.atomicBand.kind j.succ).input,
        some (w.mirrorInteriorChild j a)⟩ := by
  obtain ⟨a,rfl⟩ := ((w.shape.atomicBand.kind j.castSucc).mirrorChild _).surjective a
  have he : w.mirrorInteriorChild j ((w.shape.atomicBand.kind j.castSucc).mirrorChild _ a)=
      (w.shape.atomicBand.kind j.succ).mirrorChild _ (w.interiorChild j a) := by
    simp only [mirrorInteriorChild,Equiv.trans_apply,Equiv.symm_apply_apply]
  rw [he]
  exact ((w.shape.atomicBand.decoration j.castSucc).mirror_color
    ⟨(w.shape.atomicBand.kind j.castSucc).output,some a⟩).trans
      ((w.interior_child j a).trans
        ((w.shape.atomicBand.decoration j.succ).mirror_color
          ⟨(w.shape.atomicBand.kind j.succ).input,some (w.interiorChild j a)⟩).symm)

end IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_ShortCoordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades

variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {f h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) f h)
local notation "C" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks
/-- Column coordinates at two ports are compatible with transport across the cut seam. -/
def CutColumnCoordinatesAligned {I : Type}
    (p u : LocalPort _ (C).ports.kind) (h : D.CutPortsAdjacent q w p u)
    (e : I ≃ ((C).vertexRanks p.1).Columns p.2)
    (eu : I ≃ ((C).vertexRanks u.1).Columns u.2) : Prop :=
  e.trans ((C).portColumnMatch p u h)=eu

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable TwoFlagBand NamedBandGrades MatrixExpression
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {r : ℕ} (d : RankShape (arity q) (arity q) r)
    (hp : D.rank (D.ports.facet ⟨q,none⟩)=r)
    (hc : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.row i))
    (hc' : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.col i))
local notation "C" => D.refinedCutDiagram q d hp hc hc'
local notation "B" => D.ports.refinedBandForSeam q d
local notation "A" => D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q d)
omit [Finite V] in
lemma oldSignatureMatch :
    (B).doublePatch.SignatureMatch (doubleDecoration (B).decoration) :=
  (B).patch.double_signatureMatch (B).decoration (B).patch_signatureMatch (B).shortFirst (B).shortLast

omit [Finite V] in
lemma oldPlusSignature :
    ∀ i,portSignature (doubleDecoration (B).decoration) ((B).doublePatch.plus (.inr i)).val=
      (A).seamSignature q := by
  intro i
  rw [(B).double_signature_plus]
  cases i <;> rfl

omit [Finite V] in
lemma oldMinusSignature :
    ∀ i,portSignature (doubleDecoration (B).decoration) ((B).doublePatch.minus (.inr i)).val=
      (A).seamSignature q := by
  intro i
  rw [(B).double_signature_minus]
  cases i <;> rfl

local notation "hi" => oldSignatureMatch D q d
local notation "hp'" => oldPlusSignature D q d
local notation "hm'" => oldMinusSignature D q d

def cutOldSeam (s : S) := BandGraft.oldPort (A) q (B) s true
omit [Finite V] in
lemma cutOldSeam_arity (s : S) :
    (BandGraft.wiring (A) q (B)).seamArity (D.cutOldSeam q d s)=arity s :=
  graftLabelArity_old (A) (B).doublePatch (doubleDecoration (B).decoration) q (hi) (hp') (hm') s

lemma cutOldSideRank (s : S) (i : Option (Fin (arity s))) :
    (C).rank ((C).ports.facet ⟨D.cutOldSeam q d s,
      i.map (finCongr (D.cutOldSeam_arity q d s).symm)⟩)=D.rank (D.ports.facet ⟨s,i⟩) := by
  exact congrArg (D.ports.refinedRank q d D.rank)
    (graft_old_color (A) (B).doublePatch (doubleDecoration (B).decoration) q (hi) (hp') (hm') s i)

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_InheritedFrames
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades

variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {f h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) f h)
local notation "C" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks
local notation "B" => D.ports.refinedBandForSeam q w.shape
local notation "A" => D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)
local notation "W" => BandGraft.wiring (A) q (B)
variable (s : S) (b : Bool)
local notation "oo" => D.ports.attach.symm (s,b)
local notation "ha" => D.ports.attach.apply_symm_apply (s,b)
local notation "h0" => congrArg Prod.fst (ha)
local notation "ht" => Eq.symm (D.refinedCut_old_vertexRanks q w.shape rfl w.rowRanks w.colRanks (Sigma.fst (oo)))

def cutInheritedColumns : ((i : Fin (arity s)) × Fin (D.childDim s i)) ≃
    ((C).vertexRanks (.inl (oo).1)).Columns (oo).2 :=
  (((D.namedColumnsMatch (h0)).symm.trans (D.portNamedColumns (oo))).trans
    (LocalRanks.columnCongr (ht) (oo).2))
def cutInheritedRows : Fin (D.rank (D.ports.facet ⟨s,none⟩)) ≃
    ((C).vertexRanks (.inl (oo).1)).Parent (oo).2 :=
  (finCongr (congrArg (fun z=>D.rank (D.ports.facet ⟨z,none⟩)) (h0))).symm.trans
    (LocalRanks.parentCongr (ht) (oo).2)

lemma cutInherited_attach (hs : s≠q) :
    D.CutPortAttached q w ⟨.inl (oo).1,(oo).2⟩ (D.cutOldSeam q w.shape s,b) := by
  change (C).ports.attach ⟨.inl (oo).1,(oo).2⟩=(D.cutOldSeam q w.shape s,b)
  cases b with
  | false =>
    have hh := (W).endOf_portAt (BandGraft.oldPort (A) q (B) s true,false)
    change (W).endOf ((W).wire (BandGraft.oldPort (A) q (B) s true)).val=_ at hh
    erw [BandGraft.wire_old _ _ _ s hs] at hh
    exact hh
  | true =>
    exact (W).endOf_portAt (BandGraft.oldPort (A) q (B) s true,true)

/-- Every inherited port frame agrees with the original frame in the original seam coordinates. -/
def CutInheritedFrameCoordinates : Prop :=
  ∀ (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) K)ˣ)
    (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)))),
    (((D.namedCutPortFrames q w (D.portFrame g) T) ⟨.inl (oo).1,(oo).2⟩).reindex
      (D.cutInheritedColumns q w s b) (D.cutInheritedRows q w s b)).linearEquiv=
      D.namedSeamFrame s (g (.frame s b))

/-- The inherited column coordinates keep the original child label. -/
def CutInheritedChildLabels : Prop :=
  ∀ i : (i : Fin (arity s)) × Fin (D.childDim s i),
    (((C).ports.kind (.inl (oo).1)).childEnumeration (oo).2
      (D.cutInheritedColumns q w s b i).1).val=i.1.val

/-- The inherited column coordinates keep the position inside each child. -/
def CutInheritedColumnValues : Prop :=
  ∀ i : (i : Fin (arity s)) × Fin (D.childDim s i),
    (D.cutInheritedColumns q w s b i).2.val=i.2.val

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_InheritedSeams
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades
variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {f h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) f h) (s : S)
local notation "C" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks

def cutInheritedSeamColumns : ((i : Fin (arity s)) × Fin (D.childDim s i)) ≃
    Fin ((C).seamDim (D.cutOldSeam q w.shape s)) :=
  (Equiv.sigmaCongr (finCongr (D.cutOldSeam_arity q w.shape s).symm)
    (fun i => finCongr (D.cutOldSideRank q w.shape rfl w.rowRanks w.colRanks s (some i)).symm)).trans
      (blockIndex ((C).childDim (D.cutOldSeam q w.shape s))).symm

/-- Inherited port columns agree with the column coordinates of their cut seam. -/
def CutInheritedSeamColumnCoordinates (b : Bool) (hs : s≠q) : Prop :=
    ((D.cutInheritedColumns q w s b).trans
      ((C).portColumnIndex ⟨.inl (D.ports.attach.symm (s,b)).1,(D.ports.attach.symm (s,b)).2⟩)).trans
      (finCongr (congrArg (C).seamDim (congrArg Prod.fst (D.cutInherited_attach q w s b hs))))=
      D.cutInheritedSeamColumns q w s

/-- Inherited seam columns retain the grades of their original child coordinates. -/
def CutInheritedSeamGrades : Prop :=
  ∀ i : (i : Fin (arity s)) × Fin (D.childDim s i),
    (C).seamGrade (D.cutOldSeam q w.shape s) (D.cutInheritedSeamColumns q w s i)=i.1.val

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_MirrorCoordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades

variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {f h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) f h)
local notation "C" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks
variable (v : Fin (w.shape.atomicBand.length+1)) (p : (w.shape.atomicBand.kind v).table.Port)

variable {I : Type} (e : I ≃ (w.shape.vertexAtoms v).localRanks.Columns p)
    (hr : (w.shape.vertexAtoms v).rank ⟨p,none⟩=D.rank (D.ports.facet ⟨q,none⟩))

def cutMirrorActualColumns : I ≃ ((C).vertexRanks (.inr (.inr v))).Columns ((w.shape.atomicBand.kind v).mirrorPort p) :=
  e.trans (((w.shape.vertexAtoms v).seamColumns (w.shape.vertexAtoms v).mirror p ((w.shape.atomicBand.kind v).mirrorPort p) ((w.shape.atomicBand.kind v).mirrorChild p) (fun c => ((w.shape.vertexAtoms v).mirror_atoms ⟨p,some c⟩).symm)).trans
    (LocalRanks.columnCongr (D.namedCut_mirror_localRanks q w v) ((w.shape.atomicBand.kind v).mirrorPort p)))
def cutMirrorActualRows : Fin (D.rank (D.ports.facet ⟨q,none⟩)) ≃
    ((C).vertexRanks (.inr (.inr v))).Parent ((w.shape.atomicBand.kind v).mirrorPort p) :=
  (finCongr hr).symm.trans ((finCongr ((w.shape.vertexAtoms v).rank_of_atoms (w.shape.vertexAtoms v).mirror (((w.shape.vertexAtoms v).mirror_atoms ⟨p,none⟩).symm))).trans
    (LocalRanks.parentCongr (D.namedCut_mirror_localRanks q w v) ((w.shape.atomicBand.kind v).mirrorPort p)))

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable TwoFlagBand NamedBandGrades MatrixExpression
variable {F S V : Type} {arity : S → ℕ}
    (D : Diagram F S V arity) (q : S)
    {r : ℕ} (d : RankShape (arity q) (arity q) r)
local notation "B" => D.ports.refinedBandForSeam q d
local notation "A" => D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q d)

def cutShortSeam (b : Bool) := graftPlus (A) (B).doublePatch (.inr (.inr b))

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Seams_InternalSeams
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Internal seam equations

Compatibility of the frames on adjacent original, reflected, and transverse
branches of an identified band.
-/

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
open VertexTable
namespace BandGraft
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
    (B : RealizedBand (A.facet ⟨q,none⟩) (A.seamChildren q) (A.seamChildren q))
noncomputable abbrev PositiveBranch :=
    {a : {p : PortAt B.kind true // p∉Set.range (VariableGallery.internalPlus B.kind)} // a≠B.shortFirst}
noncomputable abbrev NegativeBranch :=
    {b : {p : PortAt B.kind false // p∉Set.range (VariableGallery.internalMinus B.kind)} // b≠B.shortLast}
noncomputable def branchPlus (a : PositiveBranch A q B) :=
  graftPlus A B.doublePatch (.inr (.inl (.inr (.inl a))))
noncomputable def branchMinus (a : PositiveBranch A q B) :=
  graftMinus A B.doublePatch (.inr (.inl (.inr (.inl a))))
noncomputable def branchNegPlus (b : NegativeBranch A q B) :=
  graftPlus A B.doublePatch (.inr (.inl (.inr (.inr b))))
noncomputable def branchNegMinus (b : NegativeBranch A q B) :=
  graftMinus A B.doublePatch (.inr (.inl (.inr (.inr b))))
lemma wire_branchPlus (a : PositiveBranch A q B) :
    (wiring A q B).wire (branchPlus A q B a)=branchMinus A q B a := by
  exact graft_wire_plus A B.doublePatch (doubleDecoration B.decoration) q
    (B.patch.double_signatureMatch B.decoration B.patch_signatureMatch B.shortFirst B.shortLast)
    (fun i => by rw [B.double_signature_plus]; cases i <;> rfl)
    (fun i => by rw [B.double_signature_minus]; cases i <;> rfl)
    (.inr (.inl (.inr (.inl a))))
lemma wire_branchNegPlus (b : NegativeBranch A q B) :
    (wiring A q B).wire (branchNegPlus A q B b)=branchNegMinus A q B b := by
  exact graft_wire_plus A B.doublePatch (doubleDecoration B.decoration) q
    (B.patch.double_signatureMatch B.decoration B.patch_signatureMatch B.shortFirst B.shortLast)
    (fun i => by rw [B.double_signature_plus]; cases i <;> rfl)
    (fun i => by rw [B.double_signature_minus]; cases i <;> rfl)
    (.inr (.inl (.inr (.inr b))))
end BandGraft
end IntegralCharacterVarieties.OccurrenceIncidence
end

end OAI
end


