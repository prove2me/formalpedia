-- Prove2me | Definitions.hex_ca.hex_8b.Def_OAIQ529CVS015
-- name    : OAIQ529CVS015
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T18:32:05.662006+00:00
-- url     : https://prove2.me/theorems/ca8b4912-b600-538b-bd1a-d0fa4bf1aa9c
-- title:
--   Definitions bundle OAIQ529CVS015 of the split of OpenAI, Integral points on character varieties of curves
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams`, carved from OpenAI's openai/math development (OpenAI, *Integral points on character varieties of curves*, OpenAI Math Release, September 25, 2026, result family 27, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 10 declarations of OpenAI's Lean: 8 definitions and 2 theorems. The definitions and types are `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MirrorChildrenMatch`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MirrorFirstFrameCoordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MirrorFrameMatch`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MirrorLastFrameCoordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MirrorLeftWordCoordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MirrorParentCoordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MirrorRightWordCoordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedMirrorRows`.
--
--   **Sources.** They come from these modules of lean/OAI/AlgebraicGeometry, in whole or in part: [`CharacterVarieties_Frames_MirrorSeamCoordinates`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/MirrorSeamCoordinates.lean), [`CharacterVarieties_Frames_MirrorSeams`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/MirrorSeams.lean), [`CharacterVarieties_Seams_InternalSeams`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Seams/InternalSeams.lean).
--
--   **Imports.** It imports the published bundles `Def_OAICharVarSeams000`, `Def_OAICharVarSeams007` and `Def_OAICharVarSeams008`; the bundles `OAIQ529CVS010` and `OAIQ529CVS012` of this split.
--
--   **Imported by** (directly, in this split): the statements `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedMirrorShortFlags_of_wordCoordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.mirrorFirst_frameCoordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.mirrorLast_frameCoordinates` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.mirrorParent_coordinates`; the proofs of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_lastMirrorSeam`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_mirrorInternalSeams`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedMirrorShortFlags_of_wordCoordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.mirrorFirst_frameCoordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.mirrorLast_frameCoordinates` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.mirrorParent_coordinates`.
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
import Definitions.hex_53.hex_ea.Def_OAIQ529CVS010
import Definitions.hex_7b.hex_f1.Def_OAIQ529CVS012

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
@[simp] theorem fin3_lit_0_2 : ((0 : Fin 3) = 2) ↔ False := by decide
@[simp] theorem fin3_lit_1_0 : ((1 : Fin 3) = 0) ↔ False := by decide
end OAICompat434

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

/-- The initial mirror frame has the first coordinates of the identified band. -/
def MirrorFirstFrameCoordinates : Prop :=
  ∀ hh : (C).HandleValues (R:=K),
    ((MatrixIso.unit ((mirrorShortGeneratorValues (D := D) (q := q) (g := g) (J := J) (w := w) (T := T) (hproper := hproper) (hmax := hmax) (handle := hh)) (.frame (D.cutShortSeam q w.shape true) false))).reindex
      (D.cutMirrorSeamColumns q w) (D.cutMirrorSeamRows q w)).linearEquiv=w.mirrorFirstFrame T

/-- The terminal mirror frame has the last coordinates of the identified band. -/
def MirrorLastFrameCoordinates : Prop :=
  ∀ hh : (C).HandleValues (R:=K),
    ((MatrixIso.unit ((mirrorShortGeneratorValues (D := D) (q := q) (g := g) (J := J) (w := w) (T := T) (hproper := hproper) (hmax := hmax) (handle := hh)) (.frame (D.cutShortSeam q w.shape true) true))).reindex
      (D.cutMirrorSeamColumns q w) (D.cutMirrorSeamRows q w)).linearEquiv=w.mirrorLastFrame T

/-- The mirror parent word has the coordinates of the conjugated cut transport. -/
def MirrorParentCoordinates : Prop :=
  ∀ hh : (C).HandleValues (R:=K),
    ((MatrixIso.unit (((C).parentWord (D.cutShortSeam q w.shape true)).eval φ (mirrorShortGeneratorValues (D := D) (q := q) (g := g) (J := J) (w := w) (T := T) (hproper := hproper) (hmax := hmax) (handle := hh)))).reindex
      (D.cutMirrorSeamRows q w) (D.cutMirrorSeamRows q w)).linearEquiv=
        cutInnerLinear (D.namedParentLinear q g) (MatrixIso.unit J).linearEquiv T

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

/-- Row coordinates of the marked short mirror seam. -/
def markedMirrorRows : Fin (D.rank (D.ports.facet ⟨q,none⟩)) ≃
    Fin ((C).seamDim (D.cutShortSeam q w.shape true)) := D.cutMirrorSeamRows q w

/-- Coordinates of the complete left word of the short mirror seam. -/
def MirrorLeftWordCoordinates : Prop :=
  ∀ hh : (C).HandleValues (R:=K),
    ((MatrixIso.unit (((C).seamLeft (D.cutShortSeam q w.shape true)).eval φ
      (mirrorShortGeneratorValues (D := D) (q := q) (g := g) (J := J) (w := w)
        (T := T) (hproper := hproper) (hmax := hmax) (handle := hh)))).reindex
      (D.markedMirrorColumns q g J w hproper hmax) (D.markedMirrorRows q g J w hproper hmax)).linearEquiv=
        (w.mirrorFirstFrame T).trans
          (cutInnerLinear (D.namedParentLinear q g) (MatrixIso.unit J).linearEquiv T)

/-- Coordinates of the complete right word of the short mirror seam. -/
def MirrorRightWordCoordinates : Prop :=
  ∀ hh : (C).HandleValues (R:=K),
    ((MatrixIso.unit (((C).seamRight (D.cutShortSeam q w.shape true)).eval φ
      (mirrorShortGeneratorValues (D := D) (q := q) (g := g) (J := J) (w := w)
        (T := T) (hproper := hproper) (hmax := hmax) (handle := hh)))).reindex
      (D.markedMirrorColumns q g J w hproper hmax) (D.markedMirrorRows q g J w hproper hmax)).linearEquiv=
        (LinearEquiv.refl K (((i : Fin (arity q)) × Fin (D.childDim q i)) → K)).trans
          (w.mirrorLastFrame T)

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
/-- The child identifications across every reflected internal seam. -/
def MirrorChildrenMatch : Prop :=
  ∀ (j : Fin w.shape.atomicBand.length),
    (C).portChildMatch
      ⟨.inr (.inr j.castSucc),(w.shape.atomicBand.kind j.castSucc).mirrorPort (w.shape.atomicBand.kind j.castSucc).output⟩
      ⟨.inr (.inr j.succ),(w.shape.atomicBand.kind j.succ).mirrorPort (w.shape.atomicBand.kind j.succ).input⟩
      (D.mirrorAdjacentSame q w j)=w.mirrorInteriorChild j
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
    (old : D.PortFrames (R:=K))
    (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))))
local notation "C" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks
local notation "FF" => D.namedCutPortFrames q w old T
/-- Compatibility of the transported frames across a reflected internal seam. -/
def MirrorFrameMatch (j : Fin w.shape.atomicBand.length) : Prop :=
    ((FF) ⟨.inr (.inr j.succ),(w.shape.atomicBand.kind j.succ).mirrorPort (w.shape.atomicBand.kind j.succ).input⟩).reindex
      ((C).portColumnMatch
        ⟨.inr (.inr j.castSucc),(w.shape.atomicBand.kind j.castSucc).mirrorPort (w.shape.atomicBand.kind j.castSucc).output⟩
        ⟨.inr (.inr j.succ),(w.shape.atomicBand.kind j.succ).mirrorPort (w.shape.atomicBand.kind j.succ).input⟩ (D.mirrorAdjacentSame q w j))
      ((C).portParentMatch
        ⟨.inr (.inr j.castSucc),(w.shape.atomicBand.kind j.castSucc).mirrorPort (w.shape.atomicBand.kind j.castSucc).output⟩
        ⟨.inr (.inr j.succ),(w.shape.atomicBand.kind j.succ).mirrorPort (w.shape.atomicBand.kind j.succ).input⟩ (D.mirrorAdjacentSame q w j))=
      (FF) ⟨.inr (.inr j.castSucc),(w.shape.atomicBand.kind j.castSucc).mirrorPort (w.shape.atomicBand.kind j.castSucc).output⟩
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end


