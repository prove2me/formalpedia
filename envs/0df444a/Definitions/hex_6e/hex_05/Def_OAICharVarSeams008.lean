-- Prove2me | Definitions.hex_6e.hex_05.Def_OAICharVarSeams008
-- name    : OAICharVarSeams008
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T15:40:30.550815+00:00
-- url     : https://prove2.me/theorems/6e05c75b-81c6-5a09-9715-fa1d23d5d46f
-- title:
--   Definitions for OpenAI's character-variety seam challenge (family 027), part 008: Cutting.MarkedDiagram
-- statement:
--   Part of the definitions that the statement `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams` reaches, with the lemmas and instances those definitions need, cut by the prove2.me carver from a port of OpenAI's modules under `lean/OAI/AlgebraicGeometry/CharacterVarieties/` (openai/math, result family 027, commit 3344da5). The code is OpenAI's, unchanged except that four uses of the newer core lemma names `ite_eq_left`, `ite_eq_right`, `dite_eq_left`, `dite_eq_right` are written `if_pos`, `if_neg`, `dif_pos`, `dif_neg`, and two `simp` calls in `twoFlagGrid_spans` are given `iSup_of_empty` (where these occur in this bundle).
--
--   OpenAI modules drawn from: Cutting.MarkedDiagram.
--
--   Definitions and structures declared (1): `refinedMarkedDiagram`.
--
--   It also holds 0 lemma(s) and 0 instance(s) that these or later definitions need.
--
--   Imports the bundles Def_OAICharVarSeams010, Def_OAICharVarSeams007; imported by Def_OAICharVarSeams009.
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
import Definitions.hex_93.hex_a3.Def_OAICharVarSeams010
import Definitions.hex_b5.hex_e7.Def_OAICharVarSeams007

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
    (hp : D.rank (D.ports.facet ⟨q,none⟩)=r)
    (hc : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.row i))
    (hc' : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.col i))
    (hproper : D.Proper) (hmax : ∀ f,D.rank f≤D.rank (D.ports.facet ⟨q,none⟩))
/-- The marked actual inverse-band diagram, retaining the order and starting
occurrence of every old boundary circle. Its mirror boundary is appended at the
selected parent; every fresh strip is precisely one genus-zero disk. Exhaustion
and incidence come from the literal graft successor, not an arbitrary template. -/
noncomputable def refinedMarkedDiagram := ({
  ports := D.ports.refinedAtomicGraft q d
  rank := D.ports.refinedRank q d D.rank
  seamRank := D.refinedAtomicGraft_seamRank q d hp hc hc'
  genus := D.refinedGenus q d
  boundaryCount := D.refinedMarkedCount q d
  boundaryLength := D.refinedMarkedLength q d
  boundaryPositive := D.refinedMarkedPositive q d
  boundarySide := D.refinedMarkedSide q d hproper hmax
  boundaryFacet := D.refinedMarkedSide_color q d hproper hmax
  boundaryNext := D.refinedMarkedSide_next q d hproper hmax
} : Diagram (D.ports.RefinedBandFacet q d) _ _ _)
end IntegralCharacterVarieties.SurfacePresentation.Diagram

end OAI
end


