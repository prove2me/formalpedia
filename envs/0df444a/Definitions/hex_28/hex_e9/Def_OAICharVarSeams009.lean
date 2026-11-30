-- Prove2me | Definitions.hex_28.hex_e9.Def_OAICharVarSeams009
-- name    : OAICharVarSeams009
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T15:52:11.102205+00:00
-- url     : https://prove2.me/theorems/28e9d874-b5c2-5d06-8554-e887c17c0df6
-- title:
--   Definitions for OpenAI's character-variety seam challenge (family 027), part 009: Frames.MarkedFrames, Seams.MarkedSurface, Seams.ProducedDiagram and 1 more modules
-- statement:
--   Part of the definitions that the statement `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams` reaches, with the lemmas and instances those definitions need, cut by the prove2.me carver from a port of OpenAI's modules under `lean/OAI/AlgebraicGeometry/CharacterVarieties/` (openai/math, result family 027, commit 3344da5). The code is OpenAI's, unchanged except that four uses of the newer core lemma names `ite_eq_left`, `ite_eq_right`, `dite_eq_left`, `dite_eq_right` are written `if_pos`, `if_neg`, `dif_pos`, `dif_neg`, and two `simp` calls in `twoFlagGrid_spans` are given `iSup_of_empty` (where these occur in this bundle).
--
--   OpenAI modules drawn from: Frames.MarkedFrames, Seams.MarkedSurface, Seams.ProducedDiagram, Seams.ProducedEquations.
--
--   Definitions and structures declared (9): `markedCutFrames`, `MarkedGeneratorValues`, `refinedMarkedHandles`, `refinedMarkedBandValues`, `refinedMarkedLiftValues`, `producedMarkedDiagram`, `producedMarkedFrames`, `producedMarkedValues`, `ProducedMarkedSeamEquations`.
--
--   It also holds 0 lemma(s) and 0 instance(s) that these or later definitions need.
--
--   Imports the bundles Def_OAICharVarSeams004, Def_OAICharVarSeams008; imported by the statement only.
--
--   Source: OpenAI's openai/math, result family 027; accompanying preprint OpenAI, "Integral points on character varieties of curves" (September 25, 2026), [PDF](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Integral-points-on-character-varieties-of-curves-September-25-2026/paper.pdf).
-- source:
--   OpenAI, "Integral points on character varieties of curves" (preprint, September 25, 2026), https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Integral-points-on-character-varieties-of-curves-September-25-2026/paper.pdf; openai/math (https://github.com/openai/math), result family 027, comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CharacterVarietiesAllSeamsSupport.lean, Apache License 2.0

import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.List
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Basic
import Mathlib.Logic.Equiv.Bool
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.Order.ModularLattice
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic
import Definitions.hex_13.hex_26.Def_OAICharVarSeams004
import Definitions.hex_6e.hex_05.Def_OAICharVarSeams008

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Frames_MarkedFrames
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence MatrixExpression NamedBandGrades
variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {f h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) f h)
    (hproper : D.Proper) (hmax : ∀ f,D.rank f≤D.rank (D.ports.facet ⟨q,none⟩))
    (old : D.PortFrames (R:=K))
    (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))))

def markedCutFrames : (D.refinedMarkedDiagram q w.shape rfl w.rowRanks w.colRanks hproper hmax).PortFrames (R:=K) :=
  D.namedCutPortFrames q w old T

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Seams_MarkedSurface
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Surface equations for marked atomic surgery

The marked band boundary words and handle coordinates preserve every
surface equation after the ordered boundary and handle gauges.
-/

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable TwoFlagBand MatrixExpression
variable {F S V R A : Type} {arity : S → ℕ} [CommRing R] [CommRing A]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {r : ℕ} (d : RankShape (arity q) (arity q) r)
    (hp : D.rank (D.ports.facet ⟨q,none⟩)=r)
    (hc : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.row i))
    (hc' : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.col i))
    (hproper : D.Proper) (hmax : ∀ f,D.rank f≤D.rank (D.ports.facet ⟨q,none⟩))
/-- Invertible matrix values on the generators of a marked cut. -/
def MarkedGeneratorValues : Type :=
  (e : (D.refinedMarkedDiagram q d hp hc hc' hproper hmax).Generator) →
    (Matrix (Fin ((D.refinedMarkedDiagram q d hp hc hc' hproper hmax).generatorRank e))
      (Fin ((D.refinedMarkedDiagram q d hp hc hc' hproper hmax).generatorRank e)) A)ˣ

variable (φ : R →+* A) (frames : (D.refinedMarkedDiagram q d hp hc hc' hproper hmax).PortFrames (R:=A))
    (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) A)ˣ)
    (J T : D.BandCutUnit (A:=A) q)
    (h : (f : F) → Fin ((D.bandCutDiagram q).genus f) → Bool →
      (Matrix (Fin (D.rank f)) (Fin (D.rank f)) A)ˣ)
def refinedMarkedHandles : (D.refinedMarkedDiagram q d hp hc hc' hproper hmax).HandleValues (R:=A) := by
  intro f i b
  cases f with
  | inl f => exact h f i b
  | inr x => exact Fin.elim0 i

def refinedMarkedBandValues :
    D.MarkedGeneratorValues q d hp hc hc' hproper hmax (A:=A) :=
  (D.refinedMarkedDiagram q d hp hc hc' hproper hmax).valuesFromPorts frames
    (D.refinedCutSideValues q d hp hc hc' (fun a=>g (.side a))
      (rebaseUnit (D.seamRank q).symm J)
      (rebaseUnit (D.seamRank q).symm (T⁻¹*J⁻¹*D.bandCutP q g*T)))
    (D.refinedMarkedHandles q d hp hc hc' hproper hmax h)
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable TwoFlagBand MatrixExpression
variable {F S V R A : Type} {arity : S → ℕ} [CommRing R] [CommRing A]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {r : ℕ} (d : RankShape (arity q) (arity q) r)
    (hp : D.rank (D.ports.facet ⟨q,none⟩)=r)
    (hc : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.row i))
    (hc' : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.col i))
    (hproper : D.Proper) (hmax : ∀ f,D.rank f≤D.rank (D.ports.facet ⟨q,none⟩))

variable (φ : R →+* A)
    (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) A)ˣ)
    (b0 : Fin (D.boundaryCount (D.bandCutParent q)))
    (i0 : Fin (D.boundaryLength (D.bandCutParent q) b0))
    (t a : D.FacetUnit (A:=A) (D.bandCutParent q))
    (frames : (D.refinedMarkedDiagram q d hp hc hc' hproper hmax).PortFrames (R:=A))

def refinedMarkedLiftValues :
    D.MarkedGeneratorValues q d hp hc hc' hproper hmax (A:=A) :=
  let g' := D.bandCutLiftGenerators q φ g b0 t a
  D.refinedMarkedBandValues q d hp hc hc' hproper hmax frames g'
    (D.bandCutChosenJ q φ g' b0 i0 a) (D.bandCutChosenT q φ g' b0 i0 t)
    (D.bandCutRetainedHandles q g' t)

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Seams_ProducedDiagram
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# A marked diagram from a field-valued solution

A solution of positive genus determines the band, marked diagram,
punctures, frames, and generator values for a nonseparating cut.
-/

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades
variable {F S V R K : Type} {arity : S → ℕ} [CommRing R] [Field K] [Algebra R K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    (hproper : D.Proper) (hmax : ∀ f,D.rank f≤D.rank (D.ports.facet ⟨q,none⟩))
    (hg : 0<D.genus (D.bandCutParent q))
    (P : D.Punctures R) (x : D.Solution P K)
    (b0 : Fin (D.boundaryCount (D.bandCutParent q)))
    (i0 : Fin (D.boundaryLength (D.bandCutParent q) b0))

def producedMarkedDiagram := D.refinedMarkedDiagram q
  (D.producedCutBand q hg P x b0 i0).shape rfl
  (D.producedCutBand q hg P x b0 i0).rowRanks
  (D.producedCutBand q hg P x b0 i0).colRanks hproper hmax

def producedMarkedFrames : (D.producedMarkedDiagram q hproper hmax hg P x b0 i0).PortFrames (R:=K) :=
  D.markedCutFrames q (D.producedCutBand q hg P x b0 i0) hproper hmax
    (D.portFrame (D.producedCutSeed q hg P x b0))
    (MatrixIso.unit (D.producedCutT q hg P x b0 i0))

def producedMarkedValues := D.refinedMarkedLiftValues q
  (D.producedCutBand q hg P x b0 i0).shape rfl
  (D.producedCutBand q hg P x b0 i0).rowRanks
  (D.producedCutBand q hg P x b0 i0).colRanks hproper hmax (algebraMap R K) x.val.val
  b0 i0 (D.bandCutHandleT q hg P x) (D.bandCutHandleA q hg P x)
  (D.producedMarkedFrames q hproper hmax hg P x b0 i0)

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Seams_ProducedEquations
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Framed seam equations on the produced marked diagram

The complete seam equations and the first short-seam equation use the
marked diagram and generator values determined by a field-valued solution.
-/

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades HomTransport
variable {F S V R K : Type} {arity : S → ℕ} [CommRing R] [Field K] [Algebra R K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    (hproper : D.Proper) (hmax : ∀ f, D.rank f ≤ D.rank (D.ports.facet ⟨q,none⟩))
    (hg : 0 < D.genus (D.bandCutParent q))
    (P : D.Punctures R) (x : D.Solution P K)
    (b0 : Fin (D.boundaryCount (D.bandCutParent q)))
    (i0 : Fin (D.boundaryLength (D.bandCutParent q) b0))

/-- The framed flag equations at every produced marked seam. -/
def ProducedMarkedSeamEquations : Prop :=
    let C := D.producedMarkedDiagram q hproper hmax hg P x b0 i0
    let v := D.producedMarkedValues q hproper hmax hg P x b0 i0
    ∀ s, SameFramedFlag (C.seamGrade s)
      (matrixUnitEquiv ((C.seamLeft s).eval (algebraMap R K) v))
      (matrixUnitEquiv ((C.seamRight s).eval (algebraMap R K) v))

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end


