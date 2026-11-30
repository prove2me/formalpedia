-- Prove2me | Definitions.hex_71.hex_b4.Def_OAIQ529CVS011
-- name    : OAIQ529CVS011
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T18:26:46.314819+00:00
-- url     : https://prove2.me/theorems/71b42075-0cea-5049-9f35-75f10601e321
-- title:
--   Definitions bundle OAIQ529CVS011 of the split of OpenAI, Integral points on character varieties of curves
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams`, carved from OpenAI's openai/math development (OpenAI, *Integral points on character varieties of curves*, OpenAI Math Release, September 25, 2026, result family 27, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 11 declarations of OpenAI's Lean: 9 definitions and 2 theorems. The definitions and types are `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.LastCutColumnsCompatible`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.LastCutNewFrameCompatible`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.LastCutOldFrameCompatible`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.LastCutRowsCompatible`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.LastShortCanonicalNewFrameCoordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.OriginalChildrenMatch`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutLastColumns`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutLastRows`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.shortSeamSideValues`.
--
--   **Sources.** They come from these modules of lean/OAI/AlgebraicGeometry, in whole or in part: [`CharacterVarieties_Frames_MirrorCoordinates`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/MirrorCoordinates.lean), [`CharacterVarieties_Frames_PortCoordinates`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/PortCoordinates.lean), [`CharacterVarieties_Frames_PositiveCoordinates`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/PositiveCoordinates.lean), [`CharacterVarieties_Frames_SeamCoordinates`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/SeamCoordinates.lean), [`CharacterVarieties_Frames_ShortCoordinates`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/ShortCoordinates.lean), [`CharacterVarieties_Seams_InternalSeams`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Seams/InternalSeams.lean).
--
--   **Imports.** It imports the published bundles `Def_OAICharVarSeams000`, `Def_OAICharVarSeams002` and `Def_OAICharVarSeams007`; the bundles `OAIQ529CVS003`, `OAIQ529CVS004`, `OAIQ529CVS005` and `OAIQ529CVS007` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ529CVS013`, `OAIQ529CVS014` and `OAIQ529CVS016`; the statements `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutLastColumn_match` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutLastColumns_block`; the proofs of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutLastColumns_block`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.mirrorChild_coordinates` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.mirrorParent_coordinates`.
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
import Definitions.hex_73.hex_b1.Def_OAICharVarSeams002
import Definitions.hex_b5.hex_e7.Def_OAICharVarSeams007
import Definitions.hex_10.hex_5d.Def_OAIQ529CVS003
import Definitions.hex_7c.hex_d5.Def_OAIQ529CVS004
import Definitions.hex_fd.hex_a6.Def_OAIQ529CVS005
import Definitions.hex_61.hex_20.Def_OAIQ529CVS007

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
open OccurrenceIncidence VertexTable TwoFlagBand NamedBandGrades MatrixExpression
variable {F S V : Type} {arity : S → ℕ}
    (D : Diagram F S V arity) (q : S)
    {r : ℕ} (d : RankShape (arity q) (arity q) r)

variable [Finite V]
    (hp : D.rank (D.ports.facet ⟨q,none⟩)=r)
    (hc : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.row i))
    (hc' : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.col i))

variable {R : Type} [CommRing R]
variable (old : D.SideValues (R:=R))
    (J Y : (Matrix (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))) R)ˣ)
/-- The side value of a short seam, in the coordinate labels of the original seam. -/
def shortSeamSideValues (b : Bool) (i : Option (Fin (arity q))) :
    (Matrix (Fin (D.rank (D.ports.facet ⟨q,i⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,i⟩))) R)ˣ :=
  rebaseUnit (D.cutShortSideRank q d hp hc hc' b i)
    (D.refinedCutSideValues q d hp hc hc' old J Y
      ⟨D.cutShortSeam q d b,i.map (finCongr (D.cutShortSeam_arity q d b).symm)⟩)

end IntegralCharacterVarieties.SurfacePresentation.Diagram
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
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades
variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {f h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) f h)
local notation "C" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks
lemma origAdjacentSame (j : Fin w.shape.atomicBand.length) :
    D.CutPortsAdjacent q w
      ⟨.inr (.inl j.castSucc),(w.shape.atomicBand.kind j.castSucc).output⟩
      ⟨.inr (.inl j.succ),(w.shape.atomicBand.kind j.succ).input⟩ := by
  change ((C).ports.attach
    ⟨.inr (.inl j.castSucc),(w.shape.atomicBand.kind j.castSucc).output⟩).1=_
  exact (congrArg Prod.fst (D.origOutput_attach q w j)).trans
    (congrArg Prod.fst (D.origInput_attach q w j.succ)).symm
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
local notation "oo" => D.ports.attach.symm (q,true)
lemma lastAdjacentSame :
    D.CutPortsAdjacent q w ⟨.inl (oo).1,(oo).2⟩
      ⟨.inr (.inl (Fin.last w.shape.atomicBand.length)),
        (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output⟩ := by
  change ((C).ports.attach ⟨.inl (oo).1,(oo).2⟩).1=_
  exact (congrArg Prod.fst (D.lastOldPositive_attach q w)).trans
    (congrArg Prod.fst (D.lastOriginalOutput_attach q w)).symm

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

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
local notation "oo" => D.ports.attach.symm (q,true)
local notation "pp" => Kind.output (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length))
/-- Compatibility of column coordinates at the positive endpoint of the cut band. -/
def LastCutColumnsCompatible : Prop :=
  D.CutColumnCoordinatesAligned q w
    ⟨.inl (oo).1,(oo).2⟩ ⟨.inr (.inl (Fin.last w.shape.atomicBand.length)),(pp)⟩
    (D.lastAdjacentSame q w)
    (D.cutLastOldActualColumns q w) (D.cutLastNewActualColumns q w)

/-- Compatibility of row coordinates at the positive endpoint of the cut band. -/
def LastCutRowsCompatible : Prop :=
    (D.cutLastOldActualRows q w).trans
      ((C).portParentMatch ⟨.inl (oo).1,(oo).2⟩ ⟨.inr (.inl (Fin.last w.shape.atomicBand.length)),(pp)⟩
        (D.lastAdjacentSame q w))=D.cutLastNewActualRows q w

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
local notation "FF" => D.namedCutPortFrames q w (D.portFrame g) T
local notation "oo" => D.ports.attach.symm (q,true)
local notation "pp" => Kind.output (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length))
/-- The old positive frame retains its named seam coordinates after the cut. -/
def LastCutOldFrameCompatible : Prop :=
    (((FF) ⟨.inl (oo).1,(oo).2⟩).reindex
      (D.cutLastOldActualColumns q w) (D.cutLastOldActualRows q w)).linearEquiv=
      D.namedSeamFrame q (g (.frame q true))

/-- The new positive frame has the terminal coordinates of the identified band. -/
def LastCutNewFrameCompatible : Prop :=
    (((FF) ⟨.inr (.inl (Fin.last w.shape.atomicBand.length)),(pp)⟩).reindex
      (D.cutLastNewActualColumns q w) (D.cutLastNewActualRows q w)).linearEquiv=w.lastFrame

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_SeamCoordinates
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
local notation "po" => D.cutLastOldPort q w
local notation "s" => D.cutOldSeam q w.shape q

def cutLastColumns : ((i : Fin (arity q)) × Fin (D.childDim q i)) ≃ Fin ((C).seamDim (s)) :=
  ((D.cutLastOldActualColumns q w).trans ((C).portColumnIndex (po))).trans
    (finCongr (congrArg (C).seamDim (congrArg Prod.fst (D.lastOldPositive_attach q w))))
def cutLastRows : Fin (D.rank (D.ports.facet ⟨q,none⟩)) ≃ Fin ((C).seamDim (s)) :=
  ((D.cutLastOldActualRows q w).trans ((C).portRowIndex (po))).trans
    (finCongr (congrArg (C).seamDim (congrArg Prod.fst (D.lastOldPositive_attach q w))))

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_PositiveCoordinates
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
    (Y : (Matrix (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))) K)ˣ)
    (handle : (D.refinedMarkedDiagram q w.shape rfl w.rowRanks w.colRanks hproper hmax).HandleValues (R:=K))
local notation "C0" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks
local notation "FF0" => D.namedCutPortFrames q w (D.portFrame g) T
local notation "s" => D.cutOldSeam q w.shape q

/-- The unmarked endpoint frame has terminal band coordinates. -/
def LastShortCanonicalNewFrameCoordinates : Prop :=
  ((MatrixIso.unit ((C0).frameValues (FF0) (s) false)).reindex
    (D.cutLastColumns q w) (D.cutLastRows q w)).linearEquiv=w.lastFrame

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
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades
variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {f h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) f h)
local notation "C" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks
/-- The child identifications across every original internal seam. -/
def OriginalChildrenMatch : Prop :=
  ∀ (j : Fin w.shape.atomicBand.length),
    (C).portChildMatch ⟨.inr (.inl j.castSucc),(w.shape.atomicBand.kind j.castSucc).output⟩
      ⟨.inr (.inl j.succ),(w.shape.atomicBand.kind j.succ).input⟩
      (D.origAdjacentSame q w j)=w.interiorChild j
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end


