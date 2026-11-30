-- Prove2me | Definitions.hex_53.hex_ea.Def_OAIQ529CVS010
-- name    : OAIQ529CVS010
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T18:24:03.586177+00:00
-- url     : https://prove2.me/theorems/53ea3364-9b85-5dbf-84bc-72dfc3470356
-- title:
--   Definitions bundle OAIQ529CVS010 of the split of OpenAI, Integral points on character varieties of curves
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams`, carved from OpenAI's openai/math development (OpenAI, *Integral points on character varieties of curves*, OpenAI Math Release, September 25, 2026, result family 27, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 9 declarations of OpenAI's Lean: 8 definitions and 1 theorem. The definitions and types are `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.CutMirrorSeamGrade`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.CutMirrorSeamRowsCoordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.FirstCutColumnsCompatible`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.FirstCutRowsCompatible`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.FirstNewFrameCoordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.LastCutColumnHasGrade`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutMirrorSeamRows`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedMirrorColumns`.
--
--   **Sources.** They come from these modules of lean/OAI/AlgebraicGeometry, in whole or in part: [`CharacterVarieties_Frames_MirrorSeamCoordinates`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/MirrorSeamCoordinates.lean), [`CharacterVarieties_Frames_MirrorSeams`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/MirrorSeams.lean), [`CharacterVarieties_Frames_PortCoordinates`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/PortCoordinates.lean), [`CharacterVarieties_Frames_ShortCoordinates`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/ShortCoordinates.lean), [`CharacterVarieties_Seams_FirstShortSeam`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Seams/FirstShortSeam.lean).
--
--   **Imports.** It imports the published bundles `Def_OAICharVarSeams000`, `Def_OAICharVarSeams007` and `Def_OAICharVarSeams008`; the bundles `OAIQ529CVS003` and `OAIQ529CVS004` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ529CVS013`, `OAIQ529CVS014`, `OAIQ529CVS015` and `OAIQ529CVS016`; the statements `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutFirstColumn_match`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutFirstRow_match`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutFirst_new_frameCoordinates` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutMirrorSeamRows_coordinates`; the proofs of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutFirstRow_match`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutFirst_new_frameCoordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutLastColumns_block`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutMirrorSeamRows_coordinates` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_firstSeam`.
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
import Definitions.hex_b5.hex_e7.Def_OAICharVarSeams007
import Definitions.hex_6e.hex_05.Def_OAICharVarSeams008
import Definitions.hex_10.hex_5d.Def_OAIQ529CVS003
import Definitions.hex_7c.hex_d5.Def_OAIQ529CVS004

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
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades
variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {f h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) f h)
local notation "C" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks
local notation "oo" => D.ports.attach.symm (q,false)
lemma firstAdjacentSame :
    D.CutPortsAdjacent q w ⟨.inl (oo).1,(oo).2⟩
      ⟨.inr (.inl 0),(w.shape.atomicBand.kind 0).input⟩ := by
  change ((C).ports.attach ⟨.inl (oo).1,(oo).2⟩).1=_
  exact (congrArg Prod.fst (D.firstOldNegative_attach q w)).trans
    (congrArg Prod.fst (D.origInput_attach q w 0)).symm

end IntegralCharacterVarieties.SurfacePresentation.Diagram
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
local notation "oo" => D.ports.attach.symm (q,false)
local notation "pp" => Kind.input (w.shape.atomicBand.kind 0)

/-- Compatibility of column coordinates at the negative endpoint of the cut band. -/
def FirstCutColumnsCompatible : Prop :=
  D.CutColumnCoordinatesAligned q w
    ⟨.inl (oo).1,(oo).2⟩ ⟨.inr (.inl 0),(pp)⟩ (D.firstAdjacentSame q w)
    (D.cutFirstOldActualColumns q w) (D.cutFirstNewActualColumns q w)

/-- Compatibility of row coordinates at the negative endpoint of the cut band. -/
def FirstCutRowsCompatible : Prop :=
    (D.cutFirstOldActualRows q w).trans
      ((C).portParentMatch ⟨.inl (oo).1,(oo).2⟩ ⟨.inr (.inl 0),(pp)⟩
        (D.firstAdjacentSame q w))=D.cutFirstNewActualRows q w

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades
variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) K)ˣ)
    {f h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) f h)
    (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))))
local notation "C" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks
local notation "oo" => D.ports.attach.symm (q,true)
/-- A positive endpoint column has the grade of its original child coordinate. -/
def LastCutColumnHasGrade (i : (i : Fin (arity q)) × Fin (D.childDim q i)) : Prop :=
    (C).seamGrade ((C).ports.attach ⟨.inl (oo).1,(oo).2⟩).1
      ((C).portColumnIndex ⟨.inl (oo).1,(oo).2⟩ (D.cutLastOldActualColumns q w i))=i.1.val

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_MirrorSeamCoordinates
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

def cutMirrorSeamRows : Fin (D.rank (D.ports.facet ⟨q,none⟩)) ≃
    Fin ((C).seamDim (D.cutShortSeam q w.shape true)) :=
  finCongr ((D.cutShortSideRank q w.shape rfl w.rowRanks w.colRanks true none).symm.trans
    ((C).seamRank (D.cutShortSeam q w.shape true)))

variable (v : Fin (w.shape.atomicBand.length+1)) (p : (w.shape.atomicBand.kind v).table.Port)
    (e : ((i : Fin (arity q)) × Fin (D.childDim q i)) ≃ (w.shape.vertexAtoms v).localRanks.Columns p)
    (hr : (w.shape.vertexAtoms v).rank ⟨p,none⟩=D.rank (D.ports.facet ⟨q,none⟩))
    (b : Bool)

/-- Mirror row coordinates agree with the short-seam enumeration. -/
def CutMirrorSeamRowsCoordinates : Prop :=
  ∀ (ha : (D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks).ports.attach
      ⟨.inr (.inr v),(w.shape.atomicBand.kind v).mirrorPort p⟩ =
      (D.cutShortSeam q w.shape true,b)),
    (C).rowsAt ⟨.inr (.inr v),(w.shape.atomicBand.kind v).mirrorPort p⟩
      (D.cutShortSeam q w.shape true) b ha (D.cutMirrorActualRows q w v p hr)=
      D.cutMirrorSeamRows q w

/-- The short mirror seam grading is the original child index. -/
def CutMirrorSeamGrade : Prop :=
  ∀ (i : (i : Fin (arity q)) × Fin (D.childDim q i)),
    (C).seamGrade (D.cutShortSeam q w.shape true) (D.cutMirrorSeamColumns q w i)=i.1.val

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_MirrorSeams
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades HomTransport

variable {F S V K R : Type} {arity : S → ℕ} [Field K] [CommRing R]
    (D : Diagram F S V arity) (q : S) [Finite V]
    (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) K)ˣ)
    (J : (Matrix (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))) K)ˣ)
    (w : IdentifiedBand (D.childDim q) (D.namedSeamFrame q (g (.frame q false)))
      (((D.namedSeamFrame q (g (.frame q false))).trans (D.namedParentLinear q g)).trans
        (MatrixIso.unit J).linearEquiv.symm))
    (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))))
    (hproper : D.Proper) (hmax : ∀ f,D.rank f≤D.rank (D.ports.facet ⟨q,none⟩))
    (φ : R →+* K)
local notation "C" => D.refinedMarkedDiagram q w.shape rfl w.rowRanks w.colRanks hproper hmax

/-- Column coordinates of the marked short mirror seam. -/
def markedMirrorColumns : ((i : Fin (arity q)) × Fin (D.childDim q i)) ≃
    Fin ((C).seamDim (D.cutShortSeam q w.shape true)) := D.cutMirrorSeamColumns q w

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Seams_FirstShortSeam
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# The first short seam

Port coordinates transport the old negative framed flag to the first short
seam of a marked cut.
-/

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades

variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) K)ˣ)
    {h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) (D.namedSeamFrame q (g (.frame q false))) h)
    (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))))
local notation "FF" => D.namedCutPortFrames q w (D.portFrame g) T
local notation "pp" => Kind.input (w.shape.atomicBand.kind 0)
/-- The first new port frame has the coordinates of the identified band. -/
def FirstNewFrameCoordinates : Prop :=
    (((FF) ⟨.inr (.inl 0),(pp)⟩).reindex
      (D.cutFirstNewActualColumns q w) (D.cutFirstNewActualRows q w)).linearEquiv=w.firstFrame
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end


