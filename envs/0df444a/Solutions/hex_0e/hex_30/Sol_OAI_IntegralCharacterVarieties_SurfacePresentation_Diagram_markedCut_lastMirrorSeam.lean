-- Prove2me | solution 1 for OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_lastMirrorSeam
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T18:33:47.618777+00:00
-- url     : https://prove2.me/submissions/4ad05335-6662-4a00-9d8f-fd98cfb4bbac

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
import Definitions.hex_88.hex_a2.Def_OAIQ529CVS014
import Definitions.hex_ca.hex_8b.Def_OAIQ529CVS015
import Theorems.hex_ca.hex_a8.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_markedMirrorShortFlags_of_wordCoordinates
import Theorems.hex_ee.hex_68.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_mirrorChild_coordinates
import Theorems.hex_a8.hex_62.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_mirrorFirst_frameCoordinates
import Theorems.hex_c5.hex_7a.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_mirrorLast_frameCoordinates
import Theorems.hex_66.hex_7b.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_mirrorParent_coordinates

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Foundation_VertexFrames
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
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma reindex_trans {α' β' γ' : Type*} [Fintype α'] [Fintype β'] [Fintype γ']
    (x : MatrixIso R α β) (y : MatrixIso R β γ)
    (a : α' ≃ α) (b : β' ≃ β) (c : γ' ≃ γ) :
    (x.trans y).reindex a c=(x.reindex a b).trans (y.reindex b c) := by
  apply ext <;> simp only [trans,reindex,Matrix.submatrix_mul_equiv]

end IntegralCharacterVarieties.MatrixIso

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
namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R α β γ : Type*} [CommRing R]
    [Fintype α] [Fintype β] [Fintype γ]
lemma linearEquiv_trans_eq (x : MatrixIso R α β) (y : MatrixIso R β γ) :
    (x.trans y).linearEquiv=x.linearEquiv.trans y.linearEquiv := by
  ext v i
  exact congrFun (linearEquiv_trans_apply x y v) i
end IntegralCharacterVarieties.MatrixIso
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
open OccurrenceIncidence VertexTable MatrixExpression
variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity)
    {α β : Type*} [Fintype α] [Fintype β]

lemma seamGrade_common {m : ℕ} (d : Fin m → ℕ) (s : S)
    (c : Fin m ≃ Fin (arity s)) (hc : ∀ i,d i=D.childDim s (c i))
    (e : ((i : Fin m) × Fin (d i)) ≃ Fin (D.seamDim s))
    (he : e=(Equiv.sigmaCongr c (fun i=>finCongr (hc i))).trans
      (blockIndex (D.childDim s)).symm)
    (hi : ∀ i,(c i).val=i.val) (i : (i : Fin m) × Fin (d i)) :
    D.seamGrade s (e i)=i.1.val := by
  rw [he]
  change ((blockIndex _) ((blockIndex _).symm _)).1.val=i.1.val
  rw [Equiv.apply_symm_apply]
  exact hi i.1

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

variable (v : Fin (w.shape.atomicBand.length+1)) (p : (w.shape.atomicBand.kind v).table.Port)
    (e : ((i : Fin (arity q)) × Fin (D.childDim q i)) ≃ (w.shape.vertexAtoms v).localRanks.Columns p)
    (hr : (w.shape.vertexAtoms v).rank ⟨p,none⟩=D.rank (D.ports.facet ⟨q,none⟩))
    (b : Bool)

lemma cutMirrorSeamColumns_grade : D.CutMirrorSeamGrade q w := by
  intro i
  exact (C).seamGrade_common (D.childDim q) (D.cutShortSeam q w.shape true)
    (finCongr (D.cutShortSeam_arity q w.shape true).symm)
    (fun j=>(D.cutShortSideRank q w.shape rfl w.rowRanks w.colRanks true (some j)).symm)
    (D.cutMirrorSeamColumns q w) rfl (fun _=>rfl) i
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_SeamFactors
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open MatrixExpression HomTransport
variable {F S V R K : Type} {arity : S → ℕ} [CommRing R] [Field K]
    (D : Diagram F S V arity) (s : S) (φ : R →+* K)
    (g : (e : D.Generator) →
      (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) K)ˣ)
    {α β : Type} [Fintype α] [Fintype β]

/-- Coordinates of the left seam word compose the frame and parent transports. -/
lemma seamLeft_coordinates
    (e : α ≃ Fin (D.seamDim s)) (f : β ≃ Fin (D.seamDim s))
    (x : (α → K) ≃ₗ[K] (β → K)) (p : (β → K) ≃ₗ[K] (β → K))
    (hx : ((MatrixIso.unit (g (.frame s false))).reindex e f).linearEquiv=x)
    (hp : ((MatrixIso.unit ((D.parentWord s).eval φ g)).reindex f f).linearEquiv=p) :
    ((MatrixIso.unit ((D.seamLeft s).eval φ g)).reindex e f).linearEquiv=x.trans p := by
  simp only [seamLeft, Term.eval, frameWord]
  erw [MatrixIso.unit_mul, MatrixIso.reindex_trans _ _ e f f,
    MatrixIso.linearEquiv_trans_eq, hx, hp]

/-- Coordinates of the right seam word compose the child inverse and frame transports. -/
lemma seamRight_coordinates
    (e : α ≃ Fin (D.seamDim s)) (f : β ≃ Fin (D.seamDim s))
    (y : (α → K) ≃ₗ[K] (β → K)) (u : (α → K) ≃ₗ[K] (α → K))
    (hy : ((MatrixIso.unit (g (.frame s true))).reindex e f).linearEquiv=y)
    (hu : ((MatrixIso.unit ((Term.block (D.childDim s)
      (fun j => Term.inv (D.childWord s j))).eval φ g)).reindex e e).linearEquiv=u) :
    ((MatrixIso.unit ((D.seamRight s).eval φ g)).reindex e f).linearEquiv=u.trans y := by
  simp only [seamRight, Term.eval, frameWord]
  erw [MatrixIso.unit_mul, MatrixIso.reindex_trans _ _ e e f,
    MatrixIso.linearEquiv_trans_eq, hy]
  exact congrArg (fun z => z.trans y) hu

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
/-- Seam grades are independent of boundary enumeration. -/
private lemma mirrorSeamGrade_canonical {F S V : Type} {arity : S → ℕ}
    [Finite S] (D : Diagram F S V arity) (s : S) (i : Fin (D.seamDim s)) :
    D.seamGrade s i=
      (SurfacePresentation.fromPorts D.ports D.rank D.genus D.seamRank).seamGrade s i := rfl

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

lemma markedMirror_grade : D.MarkedMirrorGrade q g J w hproper hmax := by
  unfold MarkedMirrorGrade
  intro i
  rw [mirrorSeamGrade_canonical]
  exact D.cutMirrorSeamColumns_grade q w i

lemma mirrorLeft_wordCoordinates
    (hx : D.MirrorFirstFrameCoordinates q g J w T hproper hmax)
    (hp : D.MirrorParentCoordinates q g J w T hproper hmax φ) :
    D.MirrorLeftWordCoordinates q g J w T hproper hmax φ := by
  unfold MirrorLeftWordCoordinates
  intro hh
  unfold MirrorFirstFrameCoordinates at hx
  unfold MirrorParentCoordinates at hp
  apply (C).seamLeft_coordinates (D.cutShortSeam q w.shape true) φ
    (mirrorShortGeneratorValues (D := D) (q := q) (g := g) (J := J) (w := w)
        (T := T) (hproper := hproper) (hmax := hmax) (handle := hh))
    (D.markedMirrorColumns q g J w hproper hmax) (D.markedMirrorRows q g J w hproper hmax)
    (w.mirrorFirstFrame T)
    (cutInnerLinear (D.namedParentLinear q g) (MatrixIso.unit J).linearEquiv T)
  · exact hx hh
  · exact hp hh

lemma mirrorRight_wordCoordinates
    (hy : D.MirrorLastFrameCoordinates q g J w T hproper hmax)
    (hu : D.MirrorChildCoordinates q g J w T hproper hmax φ) :
    D.MirrorRightWordCoordinates q g J w T hproper hmax φ := by
  unfold MirrorRightWordCoordinates
  intro hh
  unfold MirrorLastFrameCoordinates at hy
  unfold MirrorChildCoordinates at hu
  apply (C).seamRight_coordinates (D.cutShortSeam q w.shape true) φ
    (mirrorShortGeneratorValues (D := D) (q := q) (g := g) (J := J) (w := w)
      (T := T) (hproper := hproper) (hmax := hmax) (handle := hh))
    (D.markedMirrorColumns q g J w hproper hmax) (D.markedMirrorRows q g J w hproper hmax)
    (w.mirrorLastFrame T)
    (LinearEquiv.refl K (((i : Fin (arity q)) × Fin (D.childDim q i)) → K))
  · exact hy hh
  · exact hu hh


lemma markedMirrorShort_seamHolds :
    D.MarkedMirrorShortFlags q g J w T hproper hmax φ := by
  have hl := D.mirrorLeft_wordCoordinates q g J w T hproper hmax φ
    (D.mirrorFirst_frameCoordinates q g J w T hproper hmax)
    (D.mirrorParent_coordinates q g J w T hproper hmax φ)
  have hr := D.mirrorRight_wordCoordinates q g J w T hproper hmax φ
    (D.mirrorLast_frameCoordinates q g J w T hproper hmax)
    (D.mirrorChild_coordinates q g J w T hproper hmax φ)
  exact D.markedMirrorShortFlags_of_wordCoordinates q g J w T hproper hmax φ
    (D.markedMirror_grade q g J w hproper hmax) hl hr

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Seams_AllSeams
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Framed flags at every seam of a marked cut

The first, last, reflected, internal, and inherited seams satisfy their
framed flag equations.
-/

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

lemma markedCut_lastMirrorSeam_oai : D.MarkedCutLastMirrorSeam q g J w T hproper hmax φ := by
  intro handle
  have out := D.markedMirrorShort_seamHolds q g J w T hproper hmax φ handle
  exact out

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

theorem solution : type_of% @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_lastMirrorSeam_oai := @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_lastMirrorSeam_oai
