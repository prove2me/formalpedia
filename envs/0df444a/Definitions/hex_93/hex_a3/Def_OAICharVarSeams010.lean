-- Prove2me | Definitions.hex_93.hex_a3.Def_OAICharVarSeams010
-- name    : OAICharVarSeams010
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T15:26:24.122485+00:00
-- url     : https://prove2.me/theorems/93a3aef9-0933-5ef8-a458-99c31ac791d5
-- title:
--   Definitions for OpenAI's character-variety seam challenge (family 027), part 010: Cutting.MarkedDiagram
-- statement:
--   Part of the definitions that the statement `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams` reaches, with the lemmas and instances those definitions need, cut by the prove2.me carver from a port of OpenAI's modules under `lean/OAI/AlgebraicGeometry/CharacterVarieties/` (openai/math, result family 027, commit 3344da5). The code is OpenAI's, unchanged except that four uses of the newer core lemma names `ite_eq_left`, `ite_eq_right`, `dite_eq_left`, `dite_eq_right` are written `if_pos`, `if_neg`, `dif_pos`, `dif_neg`, and two `simp` calls in `twoFlagGrid_spans` are given `iSup_of_empty` (where these occur in this bundle).
--
--   OpenAI modules drawn from: Cutting.MarkedDiagram.
--
--   This bundle declares no definitions of its own: it holds lemmas that later definitions use as proof fields.
--
--   It also holds 1 lemma(s) and 0 instance(s) that these or later definitions need.
--
--   Imports the bundles Def_OAICharVarSeams000; imported by Def_OAICharVarSeams008.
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
    (hp : D.rank (D.ports.facet ⟨q,none⟩)=r)
    (hc : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.row i))
    (hc' : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.col i))
    (hproper : D.Proper) (hmax : ∀ f,D.rank f≤D.rank (D.ports.facet ⟨q,none⟩))
lemma refinedMarkedSide_next (f : D.ports.RefinedBandFacet q d)
    (b : Fin (D.refinedMarkedCount q d f)) (i : Fin (D.refinedMarkedLength q d f b)) :
    (D.ports.refinedAtomicGraft q d).vertexAssembly.corners.boundaryNext
      (D.refinedMarkedSide q d hproper hmax ⟨f,b,i⟩)=
      D.refinedMarkedSide q d hproper hmax ⟨f,b,⟨(i.val+1)%(D.refinedMarkedLength q d f b),
        Nat.mod_lt _ (D.refinedMarkedPositive q d f b)⟩⟩ :=
  (D.refinedPreDiagram q d).graftBoundaryEnumeration_next q (D.ports.refinedBandForSeam q d)
    (D.ports.refinedBandForSeam_shortRoot_injective q d) (D.refinedPreDiagram_no_child q d hproper hmax)
    (D.refinedMarkedLabel q d ⟨f,b⟩) i
end IntegralCharacterVarieties.SurfacePresentation.Diagram

end OAI
end


