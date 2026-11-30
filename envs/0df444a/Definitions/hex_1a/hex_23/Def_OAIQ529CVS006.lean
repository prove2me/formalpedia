-- Prove2me | Definitions.hex_1a.hex_23.Def_OAIQ529CVS006
-- name    : OAIQ529CVS006
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T18:22:38.836779+00:00
-- url     : https://prove2.me/theorems/1a234c8e-df2b-51d0-8f5f-de6b41507874
-- title:
--   Definitions bundle OAIQ529CVS006 of the split of OpenAI, Integral points on character varieties of curves
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams`, carved from OpenAI's openai/math development (OpenAI, *Integral points on character varieties of curves*, OpenAI Math Release, September 25, 2026, result family 27, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 10 declarations of OpenAI's Lean: 9 definitions and 1 theorem. The definitions and types are `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MarkedFirstShortFlag`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MarkedInheritedSeamFlags`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MarkedMirrorShortFlags`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MarkedNegativeBranchSeams`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MarkedOriginalSeams`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MarkedPositiveBranchSeams`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MirrorAdjacentSeamsAgree`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MirrorInputAttached`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.mirrorShortGeneratorValues`.
--
--   **Sources.** They come from these modules of lean/OAI/AlgebraicGeometry, in whole or in part: [`CharacterVarieties_Frames_InheritedSeams`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/InheritedSeams.lean), [`CharacterVarieties_Frames_MirrorSeamCoordinates`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/MirrorSeamCoordinates.lean), [`CharacterVarieties_Frames_MirrorSeams`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/MirrorSeams.lean), [`CharacterVarieties_Seams_FirstShortSeam`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Seams/FirstShortSeam.lean), [`CharacterVarieties_Seams_InternalSeams`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Seams/InternalSeams.lean), [`CharacterVarieties_Seams_MarkedSeams`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Seams/MarkedSeams.lean).
--
--   **Imports.** It imports the published bundles `Def_OAICharVarSeams000`, `Def_OAICharVarSeams002`, `Def_OAICharVarSeams008` and `Def_OAICharVarSeams009`; the bundles `OAIQ529CVS000` and `OAIQ529CVS002` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ529CVS012`; the proofs of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_firstSeam`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_inheritedSeams`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_negativeSeams` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_positiveSeams`.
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
import Definitions.hex_6e.hex_05.Def_OAICharVarSeams008
import Definitions.hex_28.hex_e9.Def_OAICharVarSeams009
import Definitions.hex_c1.hex_28.Def_OAIQ529CVS000
import Definitions.hex_9c.hex_dc.Def_OAIQ529CVS002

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
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades HomTransport
variable {F S V K R : Type} {arity : S → ℕ} [Field K] [CommRing R]
    (D : Diagram F S V arity) (q : S) [Finite V]
    (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) K)ˣ)
    {f h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) f h)
    (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))))
    (hproper : D.Proper) (hmax : ∀ f,D.rank f≤D.rank (D.ports.facet ⟨q,none⟩))
    (φ : R →+* K)
    (J Y : (Matrix (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))) K)ˣ)
local notation "C" => D.refinedMarkedDiagram q w.shape rfl w.rowRanks w.colRanks hproper hmax
local notation "FF" => D.markedCutFrames q w hproper hmax (D.portFrame g) T
local notation "gg" => valuesFromPorts (C) (FF)
  (D.refinedCutSideValues q w.shape rfl w.rowRanks w.colRanks
    (fun a=>g (Generator.side a)) J Y)

/-- A framed flag equation on an uncut seam is retained in the marked cut diagram. -/
def MarkedInheritedSeamFlags : Prop :=
  ∀ (handle : (C).HandleValues (R:=K)) (s : S), s≠q →
    SameFramedFlag (fun i : (i : Fin (arity s)) × Fin (D.childDim s i) => i.1.val)
      ((D.namedSeamFrame s (g (.frame s false))).trans (D.namedParentLinear s g))
      ((D.namedChildInverse s g).trans (D.namedSeamFrame s (g (.frame s true)))) →
    SameFramedFlag ((C).seamGrade (D.cutOldSeam q w.shape s))
      (matrixUnitEquiv (((C).seamLeft (D.cutOldSeam q w.shape s)).eval φ ((gg) handle)))
      (matrixUnitEquiv (((C).seamRight (D.cutOldSeam q w.shape s)).eval φ ((gg) handle)))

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
    (handle : (D.refinedMarkedDiagram q w.shape rfl w.rowRanks w.colRanks hproper hmax).HandleValues (R:=K))
local notation "C" => D.refinedMarkedDiagram q w.shape rfl w.rowRanks w.colRanks hproper hmax
local notation "FF" => D.markedCutFrames q w hproper hmax (D.portFrame g) T
local notation "Y" => mirrorInnerTransport (D := D) (q := q) (g := g) (J := J) (T := T)
abbrev mirrorShortGeneratorValues :
    (e : (C).Generator) →
      (Matrix (Fin ((C).generatorRank e)) (Fin ((C).generatorRank e)) K)ˣ :=
  (C).valuesFromPorts (FF)
    (D.refinedCutSideValues q w.shape rfl w.rowRanks w.colRanks (fun a=>g (.side a)) J (Y)) handle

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

/-- The short mirror seam satisfies the framed flag equation. -/
def MarkedMirrorShortFlags : Prop :=
  ∀ hh : (C).HandleValues (R:=K),
    SameFramedFlag ((C).seamGrade (D.cutShortSeam q w.shape true))
      (matrixUnitEquiv (((C).seamLeft (D.cutShortSeam q w.shape true)).eval φ
        (mirrorShortGeneratorValues (D := D) (q := q) (g := g) (J := J) (w := w)
          (T := T) (hproper := hproper) (hmax := hmax) (handle := hh))))
      (matrixUnitEquiv (((C).seamRight (D.cutShortSeam q w.shape true)).eval φ
        (mirrorShortGeneratorValues (D := D) (q := q) (g := g) (J := J) (w := w)
          (T := T) (hproper := hproper) (hmax := hmax) (handle := hh))))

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
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades HomTransport
variable {F S V K R : Type} {arity : S → ℕ} [Field K] [CommRing R]
    (D : Diagram F S V arity) (q : S) [Finite V]
    (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) K)ˣ)
    {h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) (D.namedSeamFrame q (g (.frame q false))) h)
    (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))))
variable (hproper : D.Proper) (hmax : ∀ f,D.rank f≤D.rank (D.ports.facet ⟨q,none⟩))
local notation "C" => D.refinedMarkedDiagram q w.shape rfl w.rowRanks w.colRanks hproper hmax
local notation "FF" => D.markedCutFrames q w hproper hmax (D.portFrame g) T
local notation "B" => D.ports.refinedBandForSeam q w.shape
local notation "A" => D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)
variable (φ : R →+* K) (side : D.SideValues (R:=K))
    (J Y : (Matrix (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))) K)ˣ)
/-- The first short seam inherits the old negative framed flag for every handle value. -/
def MarkedFirstShortFlag : Prop :=
  ∀ (handle :
      (D.refinedMarkedDiagram q w.shape rfl w.rowRanks w.colRanks hproper hmax).HandleValues (R:=K)),
    let gg := valuesFromPorts
      (D.refinedMarkedDiagram q w.shape rfl w.rowRanks w.colRanks hproper hmax) (FF)
      (D.refinedCutSideValues q w.shape rfl w.rowRanks w.colRanks side J Y) handle
    SameFramedFlag ((C).seamGrade (BandGraft.originalPort (A) q (B) 0 true))
      (matrixUnitEquiv (((C).seamLeft (BandGraft.originalPort (A) q (B) 0 true)).eval φ (gg)))
      (matrixUnitEquiv (((C).seamRight (BandGraft.originalPort (A) q (B) 0 true)).eval φ (gg)))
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
/-- The attachment of each reflected input port. -/
def MirrorInputAttached : Prop :=
  ∀ (j : Fin w.shape.atomicBand.length),
    (C).ports.attach ⟨.inr (.inr j.succ),(w.shape.atomicBand.kind j.succ).mirrorPort (w.shape.atomicBand.kind j.succ).input⟩=
      (BandGraft.mirrorOutput (A) q (B) j.castSucc,false)
lemma mirrorInput_attach : D.MirrorInputAttached q w := by
  intro j
  change
    (C).ports.attach ⟨.inr (.inr j.succ),(w.shape.atomicBand.kind j.succ).mirrorPort (w.shape.atomicBand.kind j.succ).input⟩=
      (BandGraft.mirrorOutput (A) q (B) j.castSucc,false)
  have hh := (W).endOf_portAt (BandGraft.mirrorOutput (A) q (B) j.castSucc,false)
  change (W).endOf ((W).wire (BandGraft.mirrorOutput (A) q (B) j.castSucc)).val=_ at hh
  erw [BandGraft.wire_mirror] at hh
  exact hh
/-- Adjacent reflected ports attach to the same seam. -/
def MirrorAdjacentSeamsAgree : Prop :=
  ∀ (j : Fin w.shape.atomicBand.length),
    ((C).ports.attach ⟨.inr (.inr j.castSucc),(w.shape.atomicBand.kind j.castSucc).mirrorPort (w.shape.atomicBand.kind j.castSucc).output⟩).1=
      ((C).ports.attach ⟨.inr (.inr j.succ),(w.shape.atomicBand.kind j.succ).mirrorPort (w.shape.atomicBand.kind j.succ).input⟩).1
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Seams_MarkedSeams
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Internal seams of a marked cut

Original, reflected, and transverse branches retain their framed seam equations
when the boundary enumeration is marked.
-/

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades HomTransport
variable {F S V K R : Type} {arity : S → ℕ} [Field K] [CommRing R]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {f h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) f h) (old : D.PortFrames (R:=K))
    (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))))
    (hproper : D.Proper) (hmax : ∀ f,D.rank f≤D.rank (D.ports.facet ⟨q,none⟩))
    (φ : R →+* K) (side : D.SideValues (R:=K))
    (J Y : (Matrix (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))) K)ˣ)
local notation "C" => D.refinedMarkedDiagram q w.shape rfl w.rowRanks w.colRanks hproper hmax
local notation "FF" => D.markedCutFrames q w hproper hmax old T
local notation "B" => D.ports.refinedBandForSeam q w.shape
local notation "A" => D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)

/-- The original internal seams satisfy their framed flag equations for every handle value. -/
def MarkedOriginalSeams : Prop :=
  ∀ (handle : (C).HandleValues (R:=K)) (k : Fin w.shape.atomicBand.length),
    let gg := valuesFromPorts (C) (FF)
      (D.refinedCutSideValues q w.shape rfl w.rowRanks w.colRanks side J Y) handle
    SameFramedFlag ((C).seamGrade (BandGraft.originalPort (A) q (B) k.succ true))
      (matrixUnitEquiv (((C).seamLeft (BandGraft.originalPort (A) q (B) k.succ true)).eval φ gg))
      (matrixUnitEquiv (((C).seamRight (BandGraft.originalPort (A) q (B) k.succ true)).eval φ gg))

/-- The positive transverse seams satisfy their framed flag equations for every handle value. -/
def MarkedPositiveBranchSeams : Prop :=
  ∀ (handle : (C).HandleValues (R:=K)) (k : BandGraft.PositiveBranch (A) q (B)),
    let gg := valuesFromPorts (C) (FF)
      (D.refinedCutSideValues q w.shape rfl w.rowRanks w.colRanks side J Y) handle
    SameFramedFlag ((C).seamGrade (BandGraft.branchPlus (A) q (B) k))
      (matrixUnitEquiv (((C).seamLeft (BandGraft.branchPlus (A) q (B) k)).eval φ gg))
      (matrixUnitEquiv (((C).seamRight (BandGraft.branchPlus (A) q (B) k)).eval φ gg))

/-- The negative transverse seams satisfy their framed flag equations for every handle value. -/
def MarkedNegativeBranchSeams : Prop :=
  ∀ (handle : (C).HandleValues (R:=K)) (k : BandGraft.NegativeBranch (A) q (B)),
    let gg := valuesFromPorts (C) (FF)
      (D.refinedCutSideValues q w.shape rfl w.rowRanks w.colRanks side J Y) handle
    SameFramedFlag ((C).seamGrade (BandGraft.branchNegPlus (A) q (B) k))
      (matrixUnitEquiv (((C).seamLeft (BandGraft.branchNegPlus (A) q (B) k)).eval φ gg))
      (matrixUnitEquiv (((C).seamRight (BandGraft.branchNegPlus (A) q (B) k)).eval φ gg))

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end


