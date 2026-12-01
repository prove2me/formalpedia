-- Prove2me | solution 1 for OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortCanonicalNew_frameCoordinates
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T18:33:44.43229+00:00
-- url     : https://prove2.me/submissions/098a3168-abba-4ff2-addf-f13702c17ee7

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
import Definitions.hex_b5.hex_e7.Def_OAICharVarSeams007
import Definitions.hex_88.hex_a2.Def_OAIQ529CVS014
import Theorems.hex_8c.hex_60.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_frameValues_coordinates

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
lemma transportFrames_reindex (h : d=e)
    (f : (p : k.table.Port) → MatrixIso R (d.Columns p) (d.Parent p)) (p : k.table.Port) :
    (transportFrames h f p).reindex (columnCongr h p) (parentCongr h p)=f p := by
  subst e
  have hc : columnCongr (d:=d) rfl p=Equiv.refl _ := Equiv.ext (fun _ => rfl)
  have hp : parentCongr (d:=d) rfl p=Equiv.refl _ := by ext i; rfl
  rw [hc,hp]
  exact MatrixIso.reindex_refl_eq _
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks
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

private lemma transportFrames_frameCoordinates
    {K I J : Type} [CommRing K] [Fintype I] [Fintype J]
    {k : Kind} {d d' : LocalRanks k} (hd : d=d')
    (f : (p : k.table.Port) → MatrixIso K (d.Columns p) (d.Parent p))
    (p : k.table.Port) (e : I ≃ d.Columns p) (r : J ≃ d.Parent p) :
    ((LocalRanks.transportFrames hd f p).reindex
      (e.trans (LocalRanks.columnCongr hd p))
      (r.trans (LocalRanks.parentCongr hd p))).linearEquiv =
      ((f p).reindex e r).linearEquiv := by
  have hh := congrArg (fun z : MatrixIso K (d.Columns p) (d.Parent p) =>
      (z.reindex e r).linearEquiv) (LocalRanks.transportFrames_reindex hd f p)
  simpa only [MatrixIso.reindex_reindex_eq] using hh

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
local notation "hn" => D.namedCut_orig_localRanks q w (Fin.last w.shape.atomicBand.length)
local notation "pp" => Kind.output (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length))
lemma cutLast_new_frameCoordinates : D.LastCutNewFrameCompatible q g w T := by
  change (((FF) ⟨.inr (.inl (Fin.last w.shape.atomicBand.length)),(pp)⟩).reindex
    (D.cutLastNewActualColumns q w) (D.cutLastNewActualRows q w)).linearEquiv=w.lastFrame
  exact transportFrames_frameCoordinates (hn)
    (w.vertexFrames (Fin.last w.shape.atomicBand.length)) (pp)
    w.lastColumns.symm (finCongr w.lastParent_rank).symm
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
local notation "pn" => lastShortBandPort (D := D) (q := q) (g := g) (J := J)
  (w := w) (hproper := hproper) (hmax := hmax)

lemma lastShortCanonicalNew_frameCoordinates_oai
    (hc : D.LastShortColumnsAligned q g J w hproper hmax)
    (hr : D.LastShortRowsAligned q g J w hproper hmax) :
    D.LastShortCanonicalNewFrameCoordinates q g J w T := by
  unfold LastShortCanonicalNewFrameCoordinates
  unfold LastShortColumnsAligned at hc
  unfold LastShortRowsAligned at hr
  have hcoordinates := (C0).frameValues_coordinates (FF0) (pn) (s) false
    (D.lastOriginalOutput_attach q w)
    (D.cutLastNewActualColumns q w) (D.cutLastNewActualRows q w)
    (D.cutLastColumns q w) (D.cutLastRows q w) hc hr
  have hframe := D.cutLast_new_frameCoordinates q g w T
  unfold LastCutNewFrameCompatible at hframe
  exact hcoordinates.trans hframe

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

theorem solution : type_of% @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortCanonicalNew_frameCoordinates_oai := @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortCanonicalNew_frameCoordinates_oai
