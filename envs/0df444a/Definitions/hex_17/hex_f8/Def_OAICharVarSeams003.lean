-- Prove2me | Definitions.hex_17.hex_f8.Def_OAICharVarSeams003
-- name    : OAICharVarSeams003
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T15:30:43.204817+00:00
-- url     : https://prove2.me/theorems/17f82d2a-2c9e-5c04-92d9-87c9de1321b8
-- title:
--   Definitions for OpenAI's character-variety seam challenge (family 027), part 003: Frames.CutFrames
-- statement:
--   Part of the definitions that the statement `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams` reaches, with the lemmas and instances those definitions need, cut by the prove2.me carver from a port of OpenAI's modules under `lean/OAI/AlgebraicGeometry/CharacterVarieties/` (openai/math, result family 027, commit 3344da5). The code is OpenAI's, unchanged except that four uses of the newer core lemma names `ite_eq_left`, `ite_eq_right`, `dite_eq_left`, `dite_eq_right` are written `if_pos`, `if_neg`, `dif_pos`, `dif_neg`, and two `simp` calls in `twoFlagGrid_spans` are given `iSup_of_empty` (where these occur in this bundle).
--
--   OpenAI modules drawn from: Frames.CutFrames.
--
--   This bundle declares no definitions of its own: it holds lemmas that later definitions use as proof fields.
--
--   It also holds 1 lemma(s) and 0 instance(s) that these or later definitions need.
--
--   Imports the bundles Def_OAICharVarSeams000; imported by Def_OAICharVarSeams005, Def_OAICharVarSeams006.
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
-- module Solutions.OAICharVarSeams.CharacterVarieties_Frames_CutFrames
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical
open OccurrenceIncidence VertexTable TwoFlagBand
variable {F S V : Type} {arity : S → ℕ} (D : Diagram F S V arity) (q : S)
variable {r : ℕ} (d : RankShape (arity q) (arity q) r)
    (hp : D.rank (D.ports.facet ⟨q,none⟩)=r)
    (hc : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.row i))
    (hc' : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.col i))
variable [Finite V]
local notation "C" => D.refinedCutDiagram q d hp hc hc'
local notation "A" => D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q d)
local notation "B" => D.ports.refinedBandForSeam q d
lemma refinedCut_vertex_rank (v) (p) (c) :
    ((C).vertexRanks v).rank p c=D.ports.refinedRank q d D.rank
      ((BandGraft.decoration A q B v).color ⟨p,c⟩) := by
  apply congrArg (D.ports.refinedRank q d D.rank)
    ((BandGraft.wiring A q B).colored_local_color (BandGraft.decoration A q B)
      (BandGraft.colorMatch A q B) ⟨v,p,c⟩)
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end


