-- Prove2me | Definitions.hex_88.hex_a2.Def_OAIQ529CVS014
-- name    : OAIQ529CVS014
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T18:32:16.03315+00:00
-- url     : https://prove2.me/theorems/88a26702-5168-52eb-852f-9632caf5b1f8
-- title:
--   Definitions bundle OAIQ529CVS014 of the split of OpenAI, Integral points on character varieties of curves
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams`, carved from OpenAI's openai/math development (OpenAI, *Integral points on character varieties of curves*, OpenAI Math Release, September 25, 2026, result family 27, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 5 declarations of OpenAI's Lean: 5 definitions. The definitions and types are `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.LastShortColumnsAligned`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.LastShortParentCoordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.LastShortRowsAligned`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MarkedMirrorGrade`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedLastShortRows`.
--
--   **Sources.** They come from these modules of lean/OAI/AlgebraicGeometry, in whole or in part: [`CharacterVarieties_Frames_MirrorSeams`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/MirrorSeams.lean), [`CharacterVarieties_Frames_PositiveCoordinates`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/PositiveCoordinates.lean).
--
--   **Imports.** It imports the published bundles `Def_OAICharVarSeams000` and `Def_OAICharVarSeams008`; the bundles `OAIQ529CVS010` and `OAIQ529CVS011` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ529CVS017` and `OAIQ529CVS018`; the statements `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortCanonicalNew_frameCoordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortColumns_aligned`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortParent_coordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortRows_aligned` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedMirrorShortFlags_of_wordCoordinates`; the proofs of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortCanonicalNew_frameCoordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortColumns_aligned`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortParent_coordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortRows_aligned`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_lastMirrorSeam` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedMirrorShortFlags_of_wordCoordinates`.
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
import Definitions.hex_6e.hex_05.Def_OAICharVarSeams008
import Definitions.hex_53.hex_ea.Def_OAIQ529CVS010
import Definitions.hex_71.hex_b4.Def_OAIQ529CVS011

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

/-- The marked short mirror seam has the original child-index grading. -/
def MarkedMirrorGrade : Prop :=
  ∀ i : (i : Fin (arity q)) × Fin (D.childDim q i),
    (C).seamGrade (D.cutShortSeam q w.shape true)
      (D.markedMirrorColumns q g J w hproper hmax i)=i.1.val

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
local notation "C" => D.refinedMarkedDiagram q w.shape rfl w.rowRanks w.colRanks hproper hmax
local notation "C0" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks
local notation "s" => D.cutOldSeam q w.shape q
local notation "pn" => lastShortBandPort (D := D) (q := q) (g := g) (J := J)
  (w := w) (hproper := hproper) (hmax := hmax)

/-- Parent coordinates for the marked positive short seam. -/
def markedLastShortRows : Fin (D.rank (D.ports.facet ⟨q,none⟩)) ≃
    Fin ((C).seamDim (s)) := D.cutLastRows q w

/-- The terminal band port and the old positive port use the same seam columns. -/
def LastShortColumnsAligned : Prop :=
  ((D.cutLastNewActualColumns q w).trans ((C0).portColumnIndex (pn))).trans
      (finCongr (congrArg (C0).seamDim (congrArg Prod.fst (D.lastOriginalOutput_attach q w))))=
    D.cutLastColumns q w

/-- The terminal band port and the old positive port use the same seam rows. -/
def LastShortRowsAligned : Prop :=
  ((D.cutLastNewActualRows q w).trans ((C0).portRowIndex (pn))).trans
      (finCongr (congrArg (C0).seamDim (congrArg Prod.fst (D.lastOriginalOutput_attach q w))))=
    D.cutLastRows q w

/-- The parent transport of the positive short seam is the chosen cut matrix. -/
def LastShortParentCoordinates : Prop :=
  ∀ hh : (C).HandleValues (R:=K),
    ((MatrixIso.unit (((C).parentWord (s)).eval φ (lastShortGeneratorValues (D := D) (q := q) (g := g) (J := J) (w := w) (T := T) (hproper := hproper) (hmax := hmax) (Y := Y) (handle := hh)))).reindex
      (D.markedLastShortRows q g J w hproper hmax) (D.markedLastShortRows q g J w hproper hmax)).linearEquiv=(MatrixIso.unit J).linearEquiv

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end


