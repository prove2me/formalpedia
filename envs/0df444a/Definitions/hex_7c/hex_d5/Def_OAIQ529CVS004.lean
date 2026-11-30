-- Prove2me | Definitions.hex_7c.hex_d5.Def_OAIQ529CVS004
-- name    : OAIQ529CVS004
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T18:22:43.842961+00:00
-- url     : https://prove2.me/theorems/7cd59f70-826c-5350-a1e3-6e4d8ae652a7
-- title:
--   Definitions bundle OAIQ529CVS004 of the split of OpenAI, Integral points on character varieties of curves
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams`, carved from OpenAI's openai/math development (OpenAI, *Integral points on character varieties of curves*, OpenAI Math Release, September 25, 2026, result family 27, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 13 declarations of OpenAI's Lean: 11 definitions and 2 theorems. The definitions and types are `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.FirstOldFrameCoordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.FirstSeamGrade`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.FirstShortSideValuesTrivial`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutFirstNewActualRows`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutFirstOldActualColumns`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutFirstOldActualRows`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutFirstOldColumns`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutFirstOldRows`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutLastNewActualColumns`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutLastOldActualColumns`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutLastOldColumns`.
--
--   **Sources.** They come from these modules of lean/OAI/AlgebraicGeometry, in whole or in part: [`CharacterVarieties_Frames_PortCoordinates`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/PortCoordinates.lean), [`CharacterVarieties_Frames_ShortCoordinates`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/ShortCoordinates.lean), [`CharacterVarieties_Seams_FirstShortSeam`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Seams/FirstShortSeam.lean).
--
--   **Imports.** It imports the published bundles `Def_OAICharVarSeams000`, `Def_OAICharVarSeams002`, `Def_OAICharVarSeams005`, `Def_OAICharVarSeams006` and `Def_OAICharVarSeams007`; the bundle `OAIQ529CVS000` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ529CVS010` and `OAIQ529CVS011`; the statements `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutFirst_grade`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutFirst_old_frameCoordinates` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.refinedCutSideValues_first`; the proofs of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutFirst_grade`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutFirst_old_frameCoordinates` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.refinedCutSideValues_first`.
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
import Definitions.hex_0a.hex_32.Def_OAICharVarSeams005
import Definitions.hex_0d.hex_ec.Def_OAICharVarSeams006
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

lemma origInput_attach (v : Fin (w.shape.atomicBand.length+1)) :
    D.CutPortAttached q w ⟨.inr (.inl v),(w.shape.atomicBand.kind v).input⟩
      (BandGraft.originalPort (A) q (B) v true,true) := by
  change (C).ports.attach ⟨.inr (.inl v),(w.shape.atomicBand.kind v).input⟩=_
  exact (W).endOf_portAt (BandGraft.originalPort (A) q (B) v true,true)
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
lemma lastOldPositive_attach :
    D.CutPortAttached q w
      ⟨.inl (D.ports.attach.symm (q,true)).1,(D.ports.attach.symm (q,true)).2⟩
      (BandGraft.oldPort (A) q (B) q true,true) := by
  change (C).ports.attach
    ⟨.inl (D.ports.attach.symm (q,true)).1,(D.ports.attach.symm (q,true)).2⟩=_
  exact (W).endOf_portAt (BandGraft.oldPort (A) q (B) q true,true)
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
local notation "oo" => D.ports.attach.symm (q,false)
local notation "h0" => congrArg Prod.fst (D.ports.attach.apply_symm_apply (q,false))
def cutFirstOldColumns : ((i : Fin (arity q)) × Fin (D.childDim q i)) ≃
    (D.vertexRanks (oo).1).Columns (oo).2 :=
  (D.namedColumnsMatch (h0)).symm.trans (D.portNamedColumns (oo))
def cutFirstOldRows : Fin (D.rank (D.ports.facet ⟨q,none⟩)) ≃
    (D.vertexRanks (oo).1).Parent (oo).2 :=
  finCongr (congrArg (fun z=>D.rank (D.ports.facet ⟨z,none⟩)) (h0)).symm
local notation "ho" => Eq.symm (D.refinedCut_old_vertexRanks q w.shape rfl w.rowRanks w.colRanks (Sigma.fst (D.ports.attach.symm (q,false))))
local notation "hn" => D.namedCut_orig_localRanks q w 0
local notation "pp" => Kind.input (w.shape.atomicBand.kind 0)
def cutFirstOldActualColumns := (D.cutFirstOldColumns q).trans (LocalRanks.columnCongr (ho) (oo).2)
def cutFirstOldActualRows := (D.cutFirstOldRows q).trans (LocalRanks.parentCongr (ho) (oo).2)
def cutFirstNewActualRows := (finCongr w.firstParent_rank).symm.trans (LocalRanks.parentCongr (hn) (pp))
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
local notation "oo" => D.ports.attach.symm (q,true)
local notation "h0" => congrArg Prod.fst (D.ports.attach.apply_symm_apply (q,true))
def cutLastOldColumns : ((i : Fin (arity q)) × Fin (D.childDim q i)) ≃
    (D.vertexRanks (oo).1).Columns (oo).2 :=
  (D.namedColumnsMatch (h0)).symm.trans (D.portNamedColumns (oo))
local notation "ho" => Eq.symm (D.refinedCut_old_vertexRanks q w.shape rfl w.rowRanks w.colRanks (Sigma.fst (D.ports.attach.symm (q,true))))
local notation "hn" => D.namedCut_orig_localRanks q w (Fin.last w.shape.atomicBand.length)
local notation "pp" => Kind.output (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length))
def cutLastOldActualColumns := (D.cutLastOldColumns q).trans (LocalRanks.columnCongr (ho) (oo).2)
def cutLastNewActualColumns := w.lastColumns.symm.trans (LocalRanks.columnCongr (hn) (pp))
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
/-- The old negative port frame has the original named seam coordinates. -/
def FirstOldFrameCoordinates : Prop :=
    (((FF) ⟨.inl (oo).1,(oo).2⟩).reindex
      (D.cutFirstOldActualColumns q w) (D.cutFirstOldActualRows q w)).linearEquiv=
      D.namedSeamFrame q (g (.frame q false))
/-- The first short seam uses the grade of the original child index. -/
def FirstSeamGrade : Prop :=
  ∀ (i : (i : Fin (arity q)) × Fin (D.childDim q i)),
    (C).seamGrade ((C).ports.attach ⟨.inl (oo).1,(oo).2⟩).1
      ((C).portColumnIndex ⟨.inl (oo).1,(oo).2⟩ (D.cutFirstOldActualColumns q w i))=i.1.val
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
/-- All side values at the first short seam are the identity. -/
def FirstShortSideValuesTrivial : Prop :=
  ∀ (i : Option (Fin ((BandGraft.wiring (A) q (B)).seamArity
      (BandGraft.originalPort (A) q (B) 0 true)))),
    D.refinedCutSideValues q d hp hc hc' old J Y
      ⟨BandGraft.originalPort (A) q (B) 0 true,i⟩=1
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end


