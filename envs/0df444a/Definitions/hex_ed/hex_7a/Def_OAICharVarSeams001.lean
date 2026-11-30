-- Prove2me | Definitions.hex_ed.hex_7a.Def_OAICharVarSeams001
-- name    : OAICharVarSeams001
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T15:28:00.876065+00:00
-- url     : https://prove2.me/theorems/ed7a9e9e-6b25-5147-83ac-b69c9f2e1da5
-- title:
--   Definitions for OpenAI's character-variety seam challenge (family 027), part 001: Cutting.MarkedDiagram
-- statement:
--   Part of the definitions that the statement `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams` reaches, with the lemmas and instances those definitions need, cut by the prove2.me carver from a port of OpenAI's modules under `lean/OAI/AlgebraicGeometry/CharacterVarieties/` (openai/math, result family 027, commit 3344da5). The code is OpenAI's, unchanged except that four uses of the newer core lemma names `ite_eq_left`, `ite_eq_right`, `dite_eq_left`, `dite_eq_right` are written `if_pos`, `if_neg`, `dif_pos`, `dif_neg`, and two `simp` calls in `twoFlagGrid_spans` are given `iSup_of_empty` (where these occur in this bundle).
--
--   OpenAI modules drawn from: Cutting.MarkedDiagram.
--
--   This bundle declares no definitions of its own: it holds lemmas that later definitions use as proof fields.
--
--   It also holds 1 lemma(s) and 0 instance(s) that these or later definitions need.
--
--   Imports the bundles Def_OAICharVarSeams000; imported by Def_OAICharVarSeams005.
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
-- module Solutions.OAICharVarSeams.CharacterVarieties_Cutting_MarkedDiagram
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# The marked inverse-band diagram and its facet colours.

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical
open OccurrenceIncidence VertexTable BandGraft TwoFlagBand
variable {F S V : Type} {arity : S → ℕ} (D : Diagram F S V arity) (q : S)
    {r : ℕ} (d : RankShape (arity q) (arity q) r)
lemma refinedCircleBase_color (c : CutCircleIndex.Label (G:=d.atomicBand.FreshStrip) D.boundaryCount) :
    (D.ports.refinedAtomicGraft q d).facet
      ((D.refinedPreDiagram q d).graftCircleBase q (D.ports.refinedBandForSeam q d)
        (D.refinedCircleLabelEquiv q d c))=
      CutCircleIndex.facet D.boundaryCount (D.ports.facet ⟨q,none⟩) c := by
  rcases c with ⟨f,b⟩|(_|x)
  · change ((D.refinedPreDiagram q d).ports.graftBand q (D.ports.refinedBandForSeam q d)).facet
      (oldEmbedding (D.refinedPreDiagram q d).ports q (D.ports.refinedBandForSeam q d)
        (D.boundaryEntry f b ⟨0,D.boundaryPositive f b⟩))=Sum.inl f
    erw [oldEmbedding_color]
    exact congrArg Sum.inl (D.boundaryFacet f b ⟨0,D.boundaryPositive f b⟩)
  · exact mirrorSide_color (D.refinedPreDiagram q d).ports q (D.ports.refinedBandForSeam q d) _
  · change ((D.refinedPreDiagram q d).ports.graftBand q (D.ports.refinedBandForSeam q d)).facet
      (bandEmbedding (D.refinedPreDiagram q d).ports q (D.ports.refinedBandForSeam q d)
        ((D.ports.refinedBandForSeam q d).origStripSide
          ((D.ports.refinedFreshEquiv q d).symm x).val.val))=Sum.inr x
    erw [bandEmbedding_color,D.ports.refinedFresh_original_color]
    exact congrArg Sum.inr ((D.ports.refinedFreshEquiv q d).apply_symm_apply x)
end IntegralCharacterVarieties.SurfacePresentation.Diagram

end OAI
end


