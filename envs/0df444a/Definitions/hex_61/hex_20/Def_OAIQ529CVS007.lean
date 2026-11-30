-- Prove2me | Definitions.hex_61.hex_20.Def_OAIQ529CVS007
-- name    : OAIQ529CVS007
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T18:22:58.781754+00:00
-- url     : https://prove2.me/theorems/61204361-387e-5f8c-8ffb-bd1ca574f9d4
-- title:
--   Definitions bundle OAIQ529CVS007 of the split of OpenAI, Integral points on character varieties of curves
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams`, carved from OpenAI's openai/math development (OpenAI, *Integral points on character varieties of curves*, OpenAI Math Release, September 25, 2026, result family 27, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 27 declarations of OpenAI's Lean: 19 definitions and 8 theorems. The definitions and types are `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MirrorFrameValuesAgree`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MirrorInternalSideValuesTrivial`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MirrorOutputAttached`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.NegativeBranchChildrenMatch`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.NegativeBranchFrameMatch`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.NegativeBranchFrameValuesAgree`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.NegativeBranchMirrorAttached`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.NegativeBranchOriginalAttached`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.NegativeBranchSameSeam`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.NegativeBranchSideValuesTrivial`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.OriginalFrameValuesAgree`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.OriginalInternalSideValuesTrivial`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.PositiveBranchChildrenMatch`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.PositiveBranchFrameMatch`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.PositiveBranchFrameValuesAgree`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.PositiveBranchMirrorAttached`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.PositiveBranchOriginalAttached`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.PositiveBranchSameSeam`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.PositiveBranchSideValuesTrivial`.
--
--   **Sources.** They come from these modules of lean/OAI/AlgebraicGeometry, in whole or in part: [`CharacterVarieties_Frames_PortCoordinates`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/PortCoordinates.lean), [`CharacterVarieties_Seams_InternalSeams`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Seams/InternalSeams.lean).
--
--   **Imports.** It imports the published bundles `Def_OAICharVarSeams000`, `Def_OAICharVarSeams002` and `Def_OAICharVarSeams007`; the bundle `OAIQ529CVS000` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ529CVS011` and `OAIQ529CVS012`; the proofs of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_negativeSeams` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_positiveSeams`.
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
import Definitions.hex_c1.hex_28.Def_OAIQ529CVS000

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

lemma origOutput_attach (j : Fin w.shape.atomicBand.length) :
    D.CutPortAttached q w
      ⟨.inr (.inl j.castSucc),(w.shape.atomicBand.kind j.castSucc).output⟩
      (BandGraft.originalPort (A) q (B) j.succ true,false) := by
  change (C).ports.attach
    ⟨.inr (.inl j.castSucc),(w.shape.atomicBand.kind j.castSucc).output⟩=_
  have hh := (W).endOf_portAt (BandGraft.originalPort (A) q (B) j.succ true,false)
  change (W).endOf ((W).wire (BandGraft.originalPort (A) q (B) j.succ true)).val=_ at hh
  erw [BandGraft.wire_original] at hh
  exact hh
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
    (old : D.PortFrames (R:=K))
    (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))))
local notation "C" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks
local notation "FF" => D.namedCutPortFrames q w old T
/-- Equality of the two frame values on an original internal seam. -/
def OriginalFrameValuesAgree (j : Fin w.shape.atomicBand.length) : Prop :=
    (C).frameValues (FF)
      (BandGraft.originalPort
        (D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)) q
        (D.ports.refinedBandForSeam q w.shape) j.succ true) false=
    (C).frameValues (FF)
      (BandGraft.originalPort
        (D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)) q
        (D.ports.refinedBandForSeam q w.shape) j.succ true) true
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable TwoFlagBand NamedBandGrades
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {r : ℕ} (d : RankShape (arity q) (arity q) r)
    (hp : D.rank (D.ports.facet ⟨q,none⟩)=r)
    (hc : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.row i))
    (hc' : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.col i))
local notation "B" => D.ports.refinedBandForSeam q d
local notation "A" => D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q d)
variable (old : D.SideValues (R:=R))
    (J Y : (Matrix (Fin (D.rank (D.ports.facet ⟨q,none⟩))) (Fin (D.rank (D.ports.facet ⟨q,none⟩))) R)ˣ)
/-- The side values on every original internal seam are trivial. -/
def OriginalInternalSideValuesTrivial : Prop :=
  ∀ (j : Fin d.atomicBand.length)
    (i : Option (Fin ((BandGraft.wiring (A) q (B)).seamArity (BandGraft.originalPort (A) q (B) j.succ true)))),
    D.refinedCutSideValues q d hp hc hc' old J Y
      ⟨BandGraft.originalPort (A) q (B) j.succ true,i⟩=1
/-- The side values on every reflected internal seam are trivial. -/
def MirrorInternalSideValuesTrivial : Prop :=
  ∀ (j : Fin d.atomicBand.length)
    (i : Option (Fin ((BandGraft.wiring (A) q (B)).seamArity (BandGraft.mirrorOutput (A) q (B) j.castSucc)))),
    D.refinedCutSideValues q d hp hc hc' old J Y
      ⟨BandGraft.mirrorOutput (A) q (B) j.castSucc,i⟩=1
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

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
/-- The attachment of each reflected output port. -/
def MirrorOutputAttached : Prop :=
  ∀ (v : Fin (w.shape.atomicBand.length+1)),
    (C).ports.attach ⟨.inr (.inr v),(w.shape.atomicBand.kind v).mirrorPort (w.shape.atomicBand.kind v).output⟩=
      (BandGraft.mirrorOutput (A) q (B) v,true)
lemma mirrorOutput_attach : D.MirrorOutputAttached q w := by
  intro v
  change
    (C).ports.attach ⟨.inr (.inr v),(w.shape.atomicBand.kind v).mirrorPort (w.shape.atomicBand.kind v).output⟩=
      (BandGraft.mirrorOutput (A) q (B) v,true)
  exact (W).endOf_portAt (BandGraft.mirrorOutput (A) q (B) v,true)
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
/-- Equality of the two frame values on a reflected internal seam. -/
def MirrorFrameValuesAgree (j : Fin w.shape.atomicBand.length) : Prop :=
    (C).frameValues (FF)
      (BandGraft.mirrorOutput
        (D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)) q
        (D.ports.refinedBandForSeam q w.shape) j.castSucc) false=
    (C).frameValues (FF)
      (BandGraft.mirrorOutput
        (D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)) q
        (D.ports.refinedBandForSeam q w.shape) j.castSucc) true
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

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
variable (a : BandGraft.PositiveBranch
  (D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)) q
  (D.ports.refinedBandForSeam q w.shape))
/-- The attachment of the original port of a positive transverse branch. -/
def PositiveBranchOriginalAttached : Prop :=
  ∀ (a : BandGraft.PositiveBranch
      (D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)) q
      (D.ports.refinedBandForSeam q w.shape)),
    (C).ports.attach ⟨.inr (.inl (a.val.val.val.1)),(a.val.val.val.2)⟩=(BandGraft.branchPlus (A) q (B) a,true)
lemma branchPos_original_attach : D.PositiveBranchOriginalAttached q w := by
  intro a
  change
    (C).ports.attach ⟨.inr (.inl (a.val.val.val.1)),(a.val.val.val.2)⟩=(BandGraft.branchPlus (A) q (B) a,true)
  exact (W).endOf_portAt (BandGraft.branchPlus (A) q (B) a,true)
/-- The attachment of the reflected port of a positive transverse branch. -/
def PositiveBranchMirrorAttached : Prop :=
  ∀ (a : BandGraft.PositiveBranch
      (D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)) q
      (D.ports.refinedBandForSeam q w.shape)),
    (C).ports.attach ⟨.inr (.inr (a.val.val.val.1)),((w.shape.atomicBand.kind (a.val.val.val.1))).mirrorPort (a.val.val.val.2)⟩=(BandGraft.branchPlus (A) q (B) a,false)
lemma branchPos_mirror_attach : D.PositiveBranchMirrorAttached q w := by
  intro a
  change
    (C).ports.attach ⟨.inr (.inr (a.val.val.val.1)),((w.shape.atomicBand.kind (a.val.val.val.1))).mirrorPort (a.val.val.val.2)⟩=(BandGraft.branchPlus (A) q (B) a,false)
  have hh := (W).endOf_portAt (BandGraft.branchPlus (A) q (B) a,false)
  change (W).endOf ((W).wire (BandGraft.branchPlus (A) q (B) a)).val=_ at hh
  erw [BandGraft.wire_branchPlus] at hh
  exact hh
/-- The two ports of each positive transverse branch attach to the same seam. -/
def PositiveBranchSameSeam : Prop :=
  ∀ (a : BandGraft.PositiveBranch
      (D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)) q
      (D.ports.refinedBandForSeam q w.shape)),
    ((C).ports.attach ⟨.inr (.inl (a.val.val.val.1)),(a.val.val.val.2)⟩).1=
    ((C).ports.attach ⟨.inr (.inr (a.val.val.val.1)),((w.shape.atomicBand.kind (a.val.val.val.1))).mirrorPort (a.val.val.val.2)⟩).1
lemma branchPos_same : D.PositiveBranchSameSeam q w := by
  intro a
  change
    ((C).ports.attach ⟨.inr (.inl (a.val.val.val.1)),(a.val.val.val.2)⟩).1=
    ((C).ports.attach ⟨.inr (.inr (a.val.val.val.1)),((w.shape.atomicBand.kind (a.val.val.val.1))).mirrorPort (a.val.val.val.2)⟩).1
  exact (congrArg Prod.fst (branchPos_original_attach D q w a)).trans
    (congrArg Prod.fst (branchPos_mirror_attach D q w a)).symm
/-- The child identifications along each positive transverse branch. -/
def PositiveBranchChildrenMatch : Prop :=
  ∀ (a : BandGraft.PositiveBranch
      (D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)) q
      (D.ports.refinedBandForSeam q w.shape)),
    (C).portChildMatch ⟨.inr (.inl (a.val.val.val.1)),(a.val.val.val.2)⟩ ⟨.inr (.inr (a.val.val.val.1)),((w.shape.atomicBand.kind (a.val.val.val.1))).mirrorPort (a.val.val.val.2)⟩
      (branchPos_same D q w a)=((w.shape.atomicBand.kind (a.val.val.val.1))).mirrorChild (a.val.val.val.2)
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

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
variable (a : BandGraft.PositiveBranch
  (D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)) q
  (D.ports.refinedBandForSeam q w.shape))
variable (old : D.PortFrames (R:=K))
    (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))))
local notation "FF" => D.namedCutPortFrames q w old T
/-- Compatibility of the transported frames across a positive transverse branch. -/
def PositiveBranchFrameMatch : Prop :=
    ((FF) ⟨.inr (.inr (a.val.val.val.1)),((w.shape.atomicBand.kind (a.val.val.val.1))).mirrorPort (a.val.val.val.2)⟩).reindex
      ((C).portColumnMatch ⟨.inr (.inl (a.val.val.val.1)),(a.val.val.val.2)⟩ ⟨.inr (.inr (a.val.val.val.1)),((w.shape.atomicBand.kind (a.val.val.val.1))).mirrorPort (a.val.val.val.2)⟩ (D.branchPos_same q w a))
      ((C).portParentMatch ⟨.inr (.inl (a.val.val.val.1)),(a.val.val.val.2)⟩ ⟨.inr (.inr (a.val.val.val.1)),((w.shape.atomicBand.kind (a.val.val.val.1))).mirrorPort (a.val.val.val.2)⟩ (D.branchPos_same q w a))=
      (FF) ⟨.inr (.inl (a.val.val.val.1)),(a.val.val.val.2)⟩
/-- Equality of the two frame values on a positive transverse branch. -/
def PositiveBranchFrameValuesAgree : Prop :=
    (C).frameValues (FF) (BandGraft.branchPlus (A) q (B) a) false=
    (C).frameValues (FF) (BandGraft.branchPlus (A) q (B) a) true
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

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
variable (a : BandGraft.NegativeBranch
  (D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)) q
  (D.ports.refinedBandForSeam q w.shape))
/-- The attachment of the original port of a negative transverse branch. -/
def NegativeBranchOriginalAttached : Prop :=
  ∀ (a : BandGraft.NegativeBranch
      (D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)) q
      (D.ports.refinedBandForSeam q w.shape)),
    (C).ports.attach ⟨.inr (.inl (a.val.val.val.1)),(a.val.val.val.2)⟩=(BandGraft.branchNegPlus (A) q (B) a,false)
lemma branchNeg_original_attach : D.NegativeBranchOriginalAttached q w := by
  intro a
  change
    (C).ports.attach ⟨.inr (.inl (a.val.val.val.1)),(a.val.val.val.2)⟩=(BandGraft.branchNegPlus (A) q (B) a,false)
  have hh := (W).endOf_portAt (BandGraft.branchNegPlus (A) q (B) a,false)
  change (W).endOf ((W).wire (BandGraft.branchNegPlus (A) q (B) a)).val=_ at hh
  erw [BandGraft.wire_branchNegPlus] at hh
  exact hh
/-- The attachment of the reflected port of a negative transverse branch. -/
def NegativeBranchMirrorAttached : Prop :=
  ∀ (a : BandGraft.NegativeBranch
      (D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)) q
      (D.ports.refinedBandForSeam q w.shape)),
    (C).ports.attach ⟨.inr (.inr (a.val.val.val.1)),((w.shape.atomicBand.kind (a.val.val.val.1))).mirrorPort (a.val.val.val.2)⟩=(BandGraft.branchNegPlus (A) q (B) a,true)
lemma branchNeg_mirror_attach : D.NegativeBranchMirrorAttached q w := by
  intro a
  change
    (C).ports.attach ⟨.inr (.inr (a.val.val.val.1)),((w.shape.atomicBand.kind (a.val.val.val.1))).mirrorPort (a.val.val.val.2)⟩=(BandGraft.branchNegPlus (A) q (B) a,true)
  exact (W).endOf_portAt (BandGraft.branchNegPlus (A) q (B) a,true)
/-- The two ports of each negative transverse branch attach to the same seam. -/
def NegativeBranchSameSeam : Prop :=
  ∀ (a : BandGraft.NegativeBranch
      (D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)) q
      (D.ports.refinedBandForSeam q w.shape)),
    ((C).ports.attach ⟨.inr (.inl (a.val.val.val.1)),(a.val.val.val.2)⟩).1=
    ((C).ports.attach ⟨.inr (.inr (a.val.val.val.1)),((w.shape.atomicBand.kind (a.val.val.val.1))).mirrorPort (a.val.val.val.2)⟩).1
lemma branchNeg_same : D.NegativeBranchSameSeam q w := by
  intro a
  change
    ((C).ports.attach ⟨.inr (.inl (a.val.val.val.1)),(a.val.val.val.2)⟩).1=
    ((C).ports.attach ⟨.inr (.inr (a.val.val.val.1)),((w.shape.atomicBand.kind (a.val.val.val.1))).mirrorPort (a.val.val.val.2)⟩).1
  exact (congrArg Prod.fst (branchNeg_original_attach D q w a)).trans
    (congrArg Prod.fst (branchNeg_mirror_attach D q w a)).symm
/-- The child identifications along each negative transverse branch. -/
def NegativeBranchChildrenMatch : Prop :=
  ∀ (a : BandGraft.NegativeBranch
      (D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)) q
      (D.ports.refinedBandForSeam q w.shape)),
    (C).portChildMatch ⟨.inr (.inl (a.val.val.val.1)),(a.val.val.val.2)⟩ ⟨.inr (.inr (a.val.val.val.1)),((w.shape.atomicBand.kind (a.val.val.val.1))).mirrorPort (a.val.val.val.2)⟩
      (branchNeg_same D q w a)=((w.shape.atomicBand.kind (a.val.val.val.1))).mirrorChild (a.val.val.val.2)
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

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
variable (a : BandGraft.NegativeBranch
  (D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)) q
  (D.ports.refinedBandForSeam q w.shape))
variable (old : D.PortFrames (R:=K))
    (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))))
local notation "FF" => D.namedCutPortFrames q w old T
/-- Compatibility of the transported frames across a negative transverse branch. -/
def NegativeBranchFrameMatch : Prop :=
    ((FF) ⟨.inr (.inr (a.val.val.val.1)),((w.shape.atomicBand.kind (a.val.val.val.1))).mirrorPort (a.val.val.val.2)⟩).reindex
      ((C).portColumnMatch ⟨.inr (.inl (a.val.val.val.1)),(a.val.val.val.2)⟩ ⟨.inr (.inr (a.val.val.val.1)),((w.shape.atomicBand.kind (a.val.val.val.1))).mirrorPort (a.val.val.val.2)⟩ (D.branchNeg_same q w a))
      ((C).portParentMatch ⟨.inr (.inl (a.val.val.val.1)),(a.val.val.val.2)⟩ ⟨.inr (.inr (a.val.val.val.1)),((w.shape.atomicBand.kind (a.val.val.val.1))).mirrorPort (a.val.val.val.2)⟩ (D.branchNeg_same q w a))=
      (FF) ⟨.inr (.inl (a.val.val.val.1)),(a.val.val.val.2)⟩
/-- Equality of the two frame values on a negative transverse branch. -/
def NegativeBranchFrameValuesAgree : Prop :=
    (C).frameValues (FF) (BandGraft.branchNegPlus (A) q (B) a) false=
    (C).frameValues (FF) (BandGraft.branchNegPlus (A) q (B) a) true
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable TwoFlagBand NamedBandGrades
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {r : ℕ} (d : RankShape (arity q) (arity q) r)
    (hp : D.rank (D.ports.facet ⟨q,none⟩)=r)
    (hc : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.row i))
    (hc' : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.col i))
local notation "B" => D.ports.refinedBandForSeam q d
local notation "A" => D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q d)
local notation "W" => BandGraft.wiring (A) q (B)
variable (old : D.SideValues (R:=R))
    (J Y : (Matrix (Fin (D.rank (D.ports.facet ⟨q,none⟩))) (Fin (D.rank (D.ports.facet ⟨q,none⟩))) R)ˣ)
/-- The side values on each positive transverse branch are trivial. -/
def PositiveBranchSideValuesTrivial : Prop :=
  ∀ (a : BandGraft.PositiveBranch (A) q (B))
    (i : Option (Fin ((W).seamArity (BandGraft.branchPlus (A) q (B) a)))),
    D.refinedCutSideValues q d hp hc hc' old J Y
      ⟨BandGraft.branchPlus (A) q (B) a,i⟩=1
/-- The side values on each negative transverse branch are trivial. -/
def NegativeBranchSideValuesTrivial : Prop :=
  ∀ (b : BandGraft.NegativeBranch (A) q (B))
    (i : Option (Fin ((W).seamArity (BandGraft.branchNegPlus (A) q (B) b)))),
    D.refinedCutSideValues q d hp hc hc' old J Y
      ⟨BandGraft.branchNegPlus (A) q (B) b,i⟩=1
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end


