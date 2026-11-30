-- Prove2me | Definitions.hex_13.hex_26.Def_OAICharVarSeams004
-- name    : OAICharVarSeams004
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T15:30:55.187156+00:00
-- url     : https://prove2.me/theorems/1326a61a-a213-5e16-b47f-d1f930f4c64f
-- title:
--   Definitions for OpenAI's character-variety seam challenge (family 027), part 004: Frames.MarkedFrames, Seams.ProducedDiagram
-- statement:
--   Part of the definitions that the statement `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams` reaches, with the lemmas and instances those definitions need, cut by the prove2.me carver from a port of OpenAI's modules under `lean/OAI/AlgebraicGeometry/CharacterVarieties/` (openai/math, result family 027, commit 3344da5). The code is OpenAI's, unchanged except that four uses of the newer core lemma names `ite_eq_left`, `ite_eq_right`, `dite_eq_left`, `dite_eq_right` are written `if_pos`, `if_neg`, `dif_pos`, `dif_neg`, and two `simp` calls in `twoFlagGrid_spans` are given `iSup_of_empty` (where these occur in this bundle).
--
--   OpenAI modules drawn from: Frames.MarkedFrames, Seams.ProducedDiagram.
--
--   Definitions and structures declared (2): `producedCutT`, `producedCutBand`.
--
--   It also holds 0 lemma(s) and 0 instance(s) that these or later definitions need.
--
--   Imports the bundles Def_OAICharVarSeams000; imported by Def_OAICharVarSeams009.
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
import Definitions.hex_09.hex_a4.Def_OAICharVarSeams000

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
    (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) K)ˣ)
    (J : (Matrix (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))) K)ˣ)
/-- A simultaneous splitting for arbitrary original generator coordinates, including the circle-
gauged coordinates of the surface equation. -/
opaque cutGeneratorWitness : IdentifiedBand (D.childDim q)
    (D.namedSeamFrame q (g (.frame q false)))
    (((D.namedSeamFrame q (g (.frame q false))).trans (D.namedParentLinear q g)).trans
      (MatrixIso.unit J).linearEquiv.symm) :=
  identifiedBand (D.namedSeamFrame q (g (.frame q false)))
    (((D.namedSeamFrame q (g (.frame q false))).trans (D.namedParentLinear q g)).trans
      (MatrixIso.unit J).linearEquiv.symm)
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

def producedCutT := rebaseUnit (D.seamRank q).symm
  (D.bandCutChosenT q (algebraMap R K) (D.producedCutSeed q hg P x b0) b0 i0
    (D.bandCutHandleT q hg P x))

def producedCutBand := D.cutGeneratorWitness q (D.producedCutSeed q hg P x b0)
  (D.producedCutJ q hg P x b0 i0)

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end


