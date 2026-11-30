-- Prove2me | Definitions.hex_10.hex_5d.Def_OAIQ529CVS003
-- name    : OAIQ529CVS003
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T18:22:41.231637+00:00
-- url     : https://prove2.me/theorems/105dc2e0-326c-5746-a1f5-7a71054a508b
-- title:
--   Definitions bundle OAIQ529CVS003 of the split of OpenAI, Integral points on character varieties of curves
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams`, carved from OpenAI's openai/math development (OpenAI, *Integral points on character varieties of curves*, OpenAI Math Release, September 25, 2026, result family 27, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 14 declarations of OpenAI's Lean: 9 definitions and 5 theorems. The definitions and types are `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.CutInheritedSeamRowCoordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.CutMirrorFrameCoordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.CutMirrorLastOutputAttached`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.CutMirrorSeamColumnsCoordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.columnsAt`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutFirstNewActualColumns`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutInheritedSeamRows`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutMirrorSeamColumns`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.rowsAt`.
--
--   **Sources.** They come from these modules of lean/OAI/AlgebraicGeometry, in whole or in part: [`CharacterVarieties_Frames_InheritedSeams`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/InheritedSeams.lean), [`CharacterVarieties_Frames_MirrorCoordinates`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/MirrorCoordinates.lean), [`CharacterVarieties_Frames_MirrorSeamCoordinates`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/MirrorSeamCoordinates.lean), [`CharacterVarieties_Frames_PortCoordinates`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/PortCoordinates.lean), [`CharacterVarieties_Frames_ShortCoordinates`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/ShortCoordinates.lean).
--
--   **Imports.** It imports the published bundles `Def_OAICharVarSeams000`, `Def_OAICharVarSeams005` and `Def_OAICharVarSeams007`; the bundles `OAIQ529CVS000` and `OAIQ529CVS002` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ529CVS010`, `OAIQ529CVS011` and `OAIQ529CVS012`; the statements `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutMirrorLastOutput_attach`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutMirrorSeamColumns_coordinates` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutMirror_frameCoordinates`; the proofs of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutMirrorLastOutput_attach`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutMirrorSeamColumns_coordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutMirror_frameCoordinates` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_inheritedSeams`.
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
import Definitions.hex_b5.hex_e7.Def_OAICharVarSeams007
import Definitions.hex_c1.hex_28.Def_OAIQ529CVS000
import Definitions.hex_9c.hex_dc.Def_OAIQ529CVS002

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
lemma firstOldNegative_attach :
    D.CutPortAttached q w
      ⟨.inl (D.ports.attach.symm (q,false)).1,(D.ports.attach.symm (q,false)).2⟩
      (BandGraft.originalPort (A) q (B) 0 true,false) := by
  change (C).ports.attach
    ⟨.inl (D.ports.attach.symm (q,false)).1,(D.ports.attach.symm (q,false)).2⟩=_
  have hh := (W).endOf_portAt (BandGraft.originalPort (A) q (B) 0 true,false)
  change (W).endOf ((W).wire (BandGraft.originalPort (A) q (B) 0 true)).val=_ at hh
  erw [BandGraft.wire_first] at hh
  exact hh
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
local notation "hn" => D.namedCut_orig_localRanks q w 0
local notation "pp" => Kind.input (w.shape.atomicBand.kind 0)
def cutFirstNewActualColumns := w.firstColumns.symm.trans (LocalRanks.columnCongr (hn) (pp))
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

def cutInheritedSeamRows : Fin (D.rank (D.ports.facet ⟨s,none⟩)) ≃
    Fin ((C).seamDim (D.cutOldSeam q w.shape s)) :=
  finCongr ((D.cutOldSideRank q w.shape rfl w.rowRanks w.colRanks s none).symm.trans
    ((C).seamRank (D.cutOldSeam q w.shape s)))

/-- Inherited port rows agree with the row coordinates of their cut seam. -/
def CutInheritedSeamRowCoordinates (b : Bool) (hs : s≠q) : Prop :=
    ((D.cutInheritedRows q w s b).trans
      ((C).portRowIndex ⟨.inl (D.ports.attach.symm (s,b)).1,(D.ports.attach.symm (s,b)).2⟩)).trans
      (finCongr (congrArg (C).seamDim (congrArg Prod.fst (D.cutInherited_attach q w s b hs))))=
      D.cutInheritedSeamRows q w s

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
variable (v : Fin (w.shape.atomicBand.length+1)) (p : (w.shape.atomicBand.kind v).table.Port)

variable {I : Type} (e : I ≃ (w.shape.vertexAtoms v).localRanks.Columns p)
    (hr : (w.shape.vertexAtoms v).rank ⟨p,none⟩=D.rank (D.ports.facet ⟨q,none⟩))

/-- Equality of the transported and aligned mirror frames in the original port coordinates. -/
def CutMirrorFrameCoordinates [Fintype I] (old : D.PortFrames (R:=K))
    (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)))) : Prop :=
    (((D.namedCutPortFrames q w old T) ⟨.inr (.inr v),((w.shape.atomicBand.kind v).mirrorPort p)⟩).reindex
      (D.cutMirrorActualColumns q w v p e) (D.cutMirrorActualRows q w v p hr)).linearEquiv=
    ((w.mirrorAlignedFrame T v p).reindex e (finCongr hr).symm).linearEquiv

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
local notation "hi" => shortSignatureMatch D q d
lemma shortPlusSignature :
    ∀ i, portSignature (doubleDecoration (B).decoration) ((B).doublePatch.plus (.inr i)).val =
      (A).seamSignature q := by
  intro i
  rw [(B).double_signature_plus]
  cases i <;> rfl

lemma shortMinusSignature :
    ∀ i, portSignature (doubleDecoration (B).decoration) ((B).doublePatch.minus (.inr i)).val =
      (A).seamSignature q := by
  intro i
  rw [(B).double_signature_minus]
  cases i <;> rfl

local notation "hp'" => shortPlusSignature D q d
local notation "hm'" => shortMinusSignature D q d

lemma cutShortSeam_arity (b : Bool) :
    (BandGraft.wiring (A) q (B)).seamArity (D.cutShortSeam q d b)=arity q :=
  graftLabelArity_short (A) (B).doublePatch (doubleDecoration (B).decoration) q (hi) (hp') (hm') b

variable [Finite V]
    (hp : D.rank (D.ports.facet ⟨q,none⟩)=r)
    (hc : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.row i))
    (hc' : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.col i))
local notation "C" => D.refinedCutDiagram q d hp hc hc'

lemma cutShortSideRank (b : Bool) (i : Option (Fin (arity q))) :
    (C).rank ((C).ports.facet ⟨D.cutShortSeam q d b,
      i.map (finCongr (D.cutShortSeam_arity q d b).symm)⟩)=D.rank (D.ports.facet ⟨q,i⟩) := by
  exact congrArg (D.ports.refinedRank q d D.rank)
    (graft_short_color (A) (B).doublePatch (doubleDecoration (B).decoration) q (hi) (hp') (hm') b i)

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable
variable {F S V : Type} {arity : S → ℕ} (D : Diagram F S V arity)
    {I : Type} (p : LocalPort V D.ports.kind) (s : S) (b : Bool)
    (hp : D.ports.attach p=(s,b))
def columnsAt (e : I ≃ (D.vertexRanks p.1).Columns p.2) : I ≃ Fin (D.seamDim s) :=
  (e.trans (D.portColumnIndex p)).trans (finCongr (congrArg D.seamDim (congrArg Prod.fst hp)))
def rowsAt (e : I ≃ (D.vertexRanks p.1).Parent p.2) : I ≃ Fin (D.seamDim s) :=
  (e.trans (D.portRowIndex p)).trans (finCongr (congrArg D.seamDim (congrArg Prod.fst hp)))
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

/-- The final mirror output belongs to the final end of the short mirror seam. -/
def CutMirrorLastOutputAttached : Prop :=
    (C).ports.attach ⟨.inr (.inr (Fin.last w.shape.atomicBand.length)),
      (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).mirrorPort
        (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output⟩=
      (D.cutShortSeam q w.shape true,true)

def cutMirrorSeamColumns : ((i : Fin (arity q)) × Fin (D.childDim q i)) ≃
    Fin ((C).seamDim (D.cutShortSeam q w.shape true)) :=
  (Equiv.sigmaCongr (finCongr (D.cutShortSeam_arity q w.shape true).symm)
    (fun i => finCongr (D.cutShortSideRank q w.shape rfl w.rowRanks w.colRanks true (some i)).symm)).trans
      (blockIndex ((C).childDim (D.cutShortSeam q w.shape true))).symm

variable (v : Fin (w.shape.atomicBand.length+1)) (p : (w.shape.atomicBand.kind v).table.Port)
    (e : ((i : Fin (arity q)) × Fin (D.childDim q i)) ≃ (w.shape.vertexAtoms v).localRanks.Columns p)
    (hr : (w.shape.vertexAtoms v).rank ⟨p,none⟩=D.rank (D.ports.facet ⟨q,none⟩))
    (b : Bool)

/-- Mirror column coordinates agree with the short-seam enumeration. -/
def CutMirrorSeamColumnsCoordinates : Prop :=
  ∀ (ha : (D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks).ports.attach
      ⟨.inr (.inr v),(w.shape.atomicBand.kind v).mirrorPort p⟩ =
      (D.cutShortSeam q w.shape true,b)),
    (∀ i,((w.shape.atomicBand.kind v).childEnumeration p (e i).1).val=i.1.val) →
    (∀ i,(e i).2.val=i.2.val) →
    (C).columnsAt ⟨.inr (.inr v),(w.shape.atomicBand.kind v).mirrorPort p⟩
      (D.cutShortSeam q w.shape true) b ha (D.cutMirrorActualColumns q w v p e)=
      D.cutMirrorSeamColumns q w

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end


