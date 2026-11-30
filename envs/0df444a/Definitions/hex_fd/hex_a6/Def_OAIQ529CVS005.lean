-- Prove2me | Definitions.hex_fd.hex_a6.Def_OAIQ529CVS005
-- name    : OAIQ529CVS005
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T18:24:44.126017+00:00
-- url     : https://prove2.me/theorems/fda64bcf-f6b9-564f-98c6-3bb2f44ca68b
-- title:
--   Definitions bundle OAIQ529CVS005 of the split of OpenAI, Integral points on character varieties of curves
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams`, carved from OpenAI's openai/math development (OpenAI, *Integral points on character varieties of curves*, OpenAI Math Release, September 25, 2026, result family 27, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 21 declarations of OpenAI's Lean: 19 definitions and 2 theorems. The definitions and types are `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MarkedCutFirstSeam`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MarkedCutInheritedSeams`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MarkedCutLastMirrorSeam`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MarkedCutMirrorInternalSeams`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MarkedCutNegativeSeams`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MarkedCutOriginalInternalSeams`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MarkedCutPositiveSeams`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MarkedCutSeamEquations`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MarkedCutSeamFlag`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MarkedCutSelectedSeam`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.MarkedMirrorSeams`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutFirstChild`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutLastNewActualRows`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutLastOldActualRows`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutLastOldPort`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutLastOldRows`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortBandPort`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortGeneratorValues`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortOldPort`.
--
--   **Sources.** They come from these modules of lean/OAI/AlgebraicGeometry, in whole or in part: [`CharacterVarieties_Frames_PortCoordinates`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/PortCoordinates.lean), [`CharacterVarieties_Frames_PositiveCoordinates`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/PositiveCoordinates.lean), [`CharacterVarieties_Frames_SeamCoordinates`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/SeamCoordinates.lean), [`CharacterVarieties_Frames_ShortCoordinates`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/ShortCoordinates.lean), [`CharacterVarieties_Seams_AllSeams`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Seams/AllSeams.lean), [`CharacterVarieties_Seams_MarkedSeams`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Seams/MarkedSeams.lean).
--
--   **Imports.** It imports the published bundles `Def_OAICharVarSeams000`, `Def_OAICharVarSeams002`, `Def_OAICharVarSeams005`, `Def_OAICharVarSeams006`, `Def_OAICharVarSeams008` and `Def_OAICharVarSeams009`; the bundles `OAIQ529CVS000` and `OAIQ529CVS002` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ529CVS011` and `OAIQ529CVS012`; the statements `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_allSeams`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_firstSeam`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_inheritedSeams`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_lastMirrorSeam`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_mirrorInternalSeams`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_negativeSeams`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_originalInternalSeams` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_positiveSeams`; the proofs of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_firstSeam`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_inheritedSeams`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_negativeSeams`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_positiveSeams` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams`.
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
import Definitions.hex_6e.hex_05.Def_OAICharVarSeams008
import Definitions.hex_28.hex_e9.Def_OAICharVarSeams009
import Definitions.hex_c1.hex_28.Def_OAIQ529CVS000
import Definitions.hex_9c.hex_dc.Def_OAIQ529CVS002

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
section OAIVecTail
variable {α : Type _}
@[simp] theorem vecConsTail4_3 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 3 = f 2 := rfl
end OAIVecTail
end OAICompat434

end OAI
end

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
lemma lastOriginalOutput_attach :
    D.CutPortAttached q w
      ⟨.inr (.inl (Fin.last w.shape.atomicBand.length)),
        (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output⟩
      (BandGraft.oldPort (A) q (B) q true,false) := by
  change (C).ports.attach
    ⟨.inr (.inl (Fin.last w.shape.atomicBand.length)),
      (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output⟩=_
  have hh := (W).endOf_portAt (BandGraft.oldPort (A) q (B) q true,false)
  change (W).endOf ((W).wire (BandGraft.oldPort (A) q (B) q true)).val=_ at hh
  erw [BandGraft.wire_last] at hh
  exact hh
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
local notation "oo" => D.ports.attach.symm (q,false)

def cutFirstChild : (D.ports.kind (oo).1).table.Child (oo).2 ≃
    (w.shape.atomicBand.kind 0).table.Child (w.shape.atomicBand.kind 0).input :=
  ((D.ports.childEquiv (oo)).trans
    (finCongr (congrArg arity (congrArg Prod.fst (D.ports.attach.apply_symm_apply (q,false)))))).trans
      w.firstChild.symm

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
local notation "oo" => D.ports.attach.symm (q,true)
local notation "h0" => congrArg Prod.fst (D.ports.attach.apply_symm_apply (q,true))
def cutLastOldRows : Fin (D.rank (D.ports.facet ⟨q,none⟩)) ≃
    (D.vertexRanks (oo).1).Parent (oo).2 :=
  finCongr (congrArg (fun z=>D.rank (D.ports.facet ⟨z,none⟩)) (h0)).symm
local notation "ho" => Eq.symm (D.refinedCut_old_vertexRanks q w.shape rfl w.rowRanks w.colRanks (Sigma.fst (D.ports.attach.symm (q,true))))
local notation "hn" => D.namedCut_orig_localRanks q w (Fin.last w.shape.atomicBand.length)
local notation "pp" => Kind.output (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length))
def cutLastOldActualRows := (D.cutLastOldRows q).trans (LocalRanks.parentCongr (ho) (oo).2)
def cutLastNewActualRows := (finCongr w.lastParent_rank).symm.trans (LocalRanks.parentCongr (hn) (pp))
end IntegralCharacterVarieties.SurfacePresentation.Diagram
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
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades
variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {f h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) f h)
local notation "C" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks
local notation "oo" => D.ports.attach.symm (q,true)
/-- The old positive port in the refined cut diagram. -/
def cutLastOldPort :
    LocalPort (V ⊕ (Fin (w.shape.atomicBand.length+1) ⊕ Fin (w.shape.atomicBand.length+1)))
      (C).ports.kind :=
  ⟨.inl (oo).1,(oo).2⟩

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
local notation "FF" => D.markedCutFrames q w hproper hmax (D.portFrame g) T
abbrev lastShortGeneratorValues :
    (e : (C).Generator) →
      (Matrix (Fin ((C).generatorRank e)) (Fin ((C).generatorRank e)) K)ˣ :=
  (C).valuesFromPorts (FF)
    (D.refinedCutSideValues q w.shape rfl w.rowRanks w.colRanks (fun a=>g (.side a)) J Y) handle
local notation "oo" => D.ports.attach.symm (q,true)
abbrev lastShortOldPort : LocalPort _ (C).ports.kind := ⟨.inl (oo).1,(oo).2⟩
abbrev lastShortBandPort : LocalPort _ (C).ports.kind :=
  ⟨.inr (.inl (Fin.last w.shape.atomicBand.length)),
    Kind.output (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length))⟩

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

/-- The reflected internal seams satisfy their framed flag equations for every handle value. -/
def MarkedMirrorSeams : Prop :=
  ∀ (handle : (C).HandleValues (R:=K)) (k : Fin w.shape.atomicBand.length),
    let gg := valuesFromPorts (C) (FF)
      (D.refinedCutSideValues q w.shape rfl w.rowRanks w.colRanks side J Y) handle
    SameFramedFlag ((C).seamGrade (BandGraft.mirrorOutput (A) q (B) k.castSucc))
      (matrixUnitEquiv (((C).seamLeft (BandGraft.mirrorOutput (A) q (B) k.castSucc)).eval φ gg))
      (matrixUnitEquiv (((C).seamRight (BandGraft.mirrorOutput (A) q (B) k.castSucc)).eval φ gg))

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
local notation "C" => D.refinedMarkedDiagram q w.shape rfl w.rowRanks w.colRanks hproper hmax
local notation "B" => D.ports.refinedBandForSeam q w.shape
local notation "A" => D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)
local notation "FF" => D.markedCutFrames q w hproper hmax (D.portFrame g) T
local notation "oldSides" => markedCutOriginalSideValues (D := D) (g := g)

local notation "Y" => markedCutInnerTransport (D := D) (q := q) (g := g) (J := J) (T := T)

/-- The framed flag equation at a seam of the marked cut. -/
abbrev MarkedCutSeamFlag (handle : (C).HandleValues (R:=K))
    (s : (BandGraft.wiring (A) q (B)).Seam) : Prop :=
  let gg := valuesFromPorts (C) (FF)
    (D.refinedCutSideValues q w.shape rfl w.rowRanks w.colRanks (oldSides) J (Y)) handle
  FramedSeamEquation (D := (C)) (g := gg) (φ := φ) s

/-- The selected old seam satisfies its framed flag equation. -/
def MarkedCutSelectedSeam : Prop :=
  ∀ (handle : (C).HandleValues (R:=K)),
    (∀ s,SameFramedFlag (fun i : (i : Fin (arity s)) × Fin (D.childDim s i) => i.1.val)
      ((D.namedSeamFrame s (g (.frame s false))).trans (D.namedParentLinear s g))
      ((D.namedChildInverse s g).trans (D.namedSeamFrame s (g (.frame s true))))) →
    D.MarkedCutSeamFlag q g J w T hproper hmax φ handle (BandGraft.oldPort (A) q (B) q true)

/-- Inherited old seams satisfy their framed flag equations. -/
def MarkedCutInheritedSeams : Prop :=
  ∀ (handle : (C).HandleValues (R:=K)),
    (∀ s,SameFramedFlag (fun i : (i : Fin (arity s)) × Fin (D.childDim s i) => i.1.val)
      ((D.namedSeamFrame s (g (.frame s false))).trans (D.namedParentLinear s g))
      ((D.namedChildInverse s g).trans (D.namedSeamFrame s (g (.frame s true))))) →
    ∀ s : S,s≠q →
    D.MarkedCutSeamFlag q g J w T hproper hmax φ handle (BandGraft.oldPort (A) q (B) s true)

/-- The first marked original seam satisfies its framed flag equation. -/
def MarkedCutFirstSeam : Prop :=
  ∀ handle : (C).HandleValues (R:=K),
    D.MarkedCutSeamFlag q g J w T hproper hmax φ handle
      (BandGraft.originalPort (A) q (B) 0 true)

/-- The internal marked original seams satisfy their framed flag equations. -/
def MarkedCutOriginalInternalSeams : Prop :=
  ∀ (handle : (C).HandleValues (R:=K)) (k : Fin ((B).length)),
    D.MarkedCutSeamFlag q g J w T hproper hmax φ handle
      (BandGraft.originalPort (A) q (B) k.succ true)

/-- The last marked mirror seam satisfies its framed flag equation. -/
def MarkedCutLastMirrorSeam : Prop :=
  ∀ handle : (C).HandleValues (R:=K),
    D.MarkedCutSeamFlag q g J w T hproper hmax φ handle
      (BandGraft.mirrorOutput (A) q (B) (Fin.last (B).length))

/-- The internal marked mirror seams satisfy their framed flag equations. -/
def MarkedCutMirrorInternalSeams : Prop :=
  ∀ (handle : (C).HandleValues (R:=K)) (k : Fin ((B).length)),
    D.MarkedCutSeamFlag q g J w T hproper hmax φ handle
      (BandGraft.mirrorOutput (A) q (B) k.castSucc)

/-- The positive seam family satisfies its framed flag equations. -/
def MarkedCutPositiveSeams : Prop :=
  ∀ (handle : (C).HandleValues (R:=K)) (a : BandGraft.PositiveBranch (A) q (B)),
    D.MarkedCutSeamFlag q g J w T hproper hmax φ handle (BandGraft.branchPlus (A) q (B) a)

/-- The negative seam family satisfies its framed flag equations. -/
def MarkedCutNegativeSeams : Prop :=
  ∀ (handle : (C).HandleValues (R:=K)) (a : BandGraft.NegativeBranch (A) q (B)),
    D.MarkedCutSeamFlag q g J w T hproper hmax φ handle (BandGraft.branchNegPlus (A) q (B) a)

/-- All seam equations of a marked cut follow from the original named seam flags. -/
def MarkedCutSeamEquations : Prop :=
  ∀ (handle : (C).HandleValues (R:=K)),
    (∀ s,SameFramedFlag (fun i : (i : Fin (arity s)) × Fin (D.childDim s i) => i.1.val)
      ((D.namedSeamFrame s (g (.frame s false))).trans (D.namedParentLinear s g))
      ((D.namedChildInverse s g).trans (D.namedSeamFrame s (g (.frame s true))))) →
    ∀ s,D.MarkedCutSeamFlag q g J w T hproper hmax φ handle s

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end


