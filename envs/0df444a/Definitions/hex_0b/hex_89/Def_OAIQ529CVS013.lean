-- Prove2me | Definitions.hex_0b.hex_89.Def_OAIQ529CVS013
-- name    : OAIQ529CVS013
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T18:27:48.92942+00:00
-- url     : https://prove2.me/theorems/0b897dd9-d529-5aaf-b032-5adb337202ae
-- title:
--   Definitions bundle OAIQ529CVS013 of the split of OpenAI, Integral points on character varieties of curves
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams`, carved from OpenAI's openai/math development (OpenAI, *Integral points on character varieties of curves*, OpenAI Math Release, September 25, 2026, result family 27, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 3 declarations of OpenAI's Lean: 3 definitions. The definitions and types are `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.FirstLocalFrameFlag`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.LastShortChildCoordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedLastShortColumns`.
--
--   **Sources.** They come from these modules of lean/OAI/AlgebraicGeometry, in whole or in part: [`CharacterVarieties_Frames_PositiveCoordinates`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/PositiveCoordinates.lean), [`CharacterVarieties_Seams_FirstShortSeam`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Seams/FirstShortSeam.lean).
--
--   **Imports.** It imports the published bundles `Def_OAICharVarSeams000`, `Def_OAICharVarSeams007` and `Def_OAICharVarSeams008`; the bundles `OAIQ529CVS010` and `OAIQ529CVS011` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ529CVS017` and `OAIQ529CVS018`; the statements `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutFirst_localFrameFlag` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortChild_coordinates`; the proofs of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutFirst_localFrameFlag` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortChild_coordinates`.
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
import Definitions.hex_71.hex_b4.Def_OAIQ529CVS011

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
local notation "s" => D.cutOldSeam q w.shape q

/-- Child coordinates for the marked positive short seam. -/
def markedLastShortColumns : ((i : Fin (arity q)) × Fin (D.childDim q i)) ≃
    Fin ((C).seamDim (s)) := D.cutLastColumns q w

/-- The ordered child inverse of the positive short seam retains its named coordinates. -/
def LastShortChildCoordinates : Prop :=
  ∀ hh : (C).HandleValues (R:=K),
    ((MatrixIso.unit ((Term.block ((C).childDim (s))
      (fun j => Term.inv ((C).childWord (s) j))).eval φ (lastShortGeneratorValues (D := D) (q := q) (g := g) (J := J) (w := w) (T := T) (hproper := hproper) (hmax := hmax) (Y := Y) (handle := hh)))).reindex
      (D.markedLastShortColumns q g J w hproper hmax) (D.markedLastShortColumns q g J w hproper hmax)).linearEquiv=D.namedChildInverse q g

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
local notation "C" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks
local notation "FF" => D.namedCutPortFrames q w (D.portFrame g) T
local notation "oo" => D.ports.attach.symm (q,false)
local notation "pp" => Kind.input (w.shape.atomicBand.kind 0)
/-- The local frames at the first short seam determine the same graded flag. -/
def FirstLocalFrameFlag : Prop :=
    SameFramedFlag (fun i => (C).seamGrade ((C).ports.attach ⟨.inl (oo).1,(oo).2⟩).1
      ((C).portColumnIndex ⟨.inl (oo).1,(oo).2⟩ i))
      ((FF) ⟨.inl (oo).1,(oo).2⟩).linearEquiv
      (((FF) ⟨.inr (.inl 0),(pp)⟩).reindex
        ((C).portColumnMatch ⟨.inl (oo).1,(oo).2⟩ ⟨.inr (.inl 0),(pp)⟩ (D.firstAdjacentSame q w))
        ((C).portParentMatch ⟨.inl (oo).1,(oo).2⟩ ⟨.inr (.inl 0),(pp)⟩ (D.firstAdjacentSame q w))).linearEquiv
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end


