-- Prove2me | solution 1 for OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedFirstShort_seamHolds
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T18:53:09.492677+00:00
-- url     : https://prove2.me/submissions/9134e31c-a2ba-4ecf-a9e2-44d0a0431e77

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
import Definitions.hex_1a.hex_23.Def_OAIQ529CVS006
import Definitions.hex_53.hex_ea.Def_OAIQ529CVS010
import Theorems.hex_a4.hex_a2.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_cutFirst_localFrameFlag
import Theorems.hex_25.hex_90.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_frameValues_seam_flag_of_ports
import Theorems.hex_74.hex_ad.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_refinedCutSideValues_first
import Theorems.hex_16.hex_08.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_trivialSides_seamHolds_of_flag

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
lemma markedFirstShort_seamHolds_oai : D.MarkedFirstShortFlag q g w T hproper hmax φ side J Y := by
  intro handle
  let gg := valuesFromPorts
    (D.refinedMarkedDiagram q w.shape rfl w.rowRanks w.colRanks hproper hmax) (FF)
    (D.refinedCutSideValues q w.shape rfl w.rowRanks w.colRanks side J Y) handle
  change
    SameFramedFlag ((C).seamGrade (BandGraft.originalPort (A) q (B) 0 true))
      (matrixUnitEquiv (((C).seamLeft (BandGraft.originalPort (A) q (B) 0 true)).eval φ (gg)))
      (matrixUnitEquiv (((C).seamRight (BandGraft.originalPort (A) q (B) 0 true)).eval φ (gg)))
  exact (C).trivialSides_seamHolds_of_flag φ (gg) _
    (D.refinedCutSideValues_first q w.shape rfl w.rowRanks w.colRanks side J Y none)
    (fun i=>D.refinedCutSideValues_first q w.shape rfl w.rowRanks w.colRanks side J Y (some i))
    ((C).frameValues_seam_flag_of_ports (FF) _ _ _
      (D.firstOldNegative_attach q w) (D.origInput_attach q w 0)
      (D.firstAdjacentSame q w) (D.cutFirst_localFrameFlag q g w T))
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

theorem solution : type_of% @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedFirstShort_seamHolds_oai := @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedFirstShort_seamHolds_oai
