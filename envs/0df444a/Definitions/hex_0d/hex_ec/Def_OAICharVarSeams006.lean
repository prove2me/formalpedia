-- Prove2me | Definitions.hex_0d.hex_ec.Def_OAICharVarSeams006
-- name    : OAICharVarSeams006
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T15:32:16.258897+00:00
-- url     : https://prove2.me/theorems/0decd129-04ad-5d9a-bf8d-76cb3952a0de
-- title:
--   Definitions for OpenAI's character-variety seam challenge (family 027), part 006: Frames.CutFrames
-- statement:
--   Part of the definitions that the statement `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams` reaches, with the lemmas and instances those definitions need, cut by the prove2.me carver from a port of OpenAI's modules under `lean/OAI/AlgebraicGeometry/CharacterVarieties/` (openai/math, result family 027, commit 3344da5). The code is OpenAI's, unchanged except that four uses of the newer core lemma names `ite_eq_left`, `ite_eq_right`, `dite_eq_left`, `dite_eq_right` are written `if_pos`, `if_neg`, `dif_pos`, `dif_neg`, and two `simp` calls in `twoFlagGrid_spans` are given `iSup_of_empty` (where these occur in this bundle).
--
--   OpenAI modules drawn from: Frames.CutFrames.
--
--   Definitions and structures declared (1): `refinedOldFrames`.
--
--   It also holds 1 lemma(s) and 0 instance(s) that these or later definitions need.
--
--   Imports the bundles Def_OAICharVarSeams003; imported by Def_OAICharVarSeams007.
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
import Definitions.hex_17.hex_f8.Def_OAICharVarSeams003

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
lemma refinedCut_old_vertexRanks (v : V) : (C).vertexRanks (.inl v)=D.vertexRanks v := by
  apply LocalRanks.ext_rank
  funext p c
  rw [D.refinedCut_vertex_rank q d hp hc hc']
  rfl

variable {R : Type} [CommRing R]
def refinedOldFrames (f : D.PortFrames (R:=R)) (v : V) :
    (p : D.ports.kind v |>.table.Port) →
      @MatrixIso R _ (((C).vertexRanks (.inl v)).Columns p) (((C).vertexRanks (.inl v)).Parent p)
        (((C).vertexRanks (.inl v)).fintypeColumns p) inferInstance :=
  LocalRanks.transportFrames (D.refinedCut_old_vertexRanks q d hp hc hc' v).symm
    (fun p => f ⟨v,p⟩)

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end


