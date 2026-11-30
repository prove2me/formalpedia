-- Prove2me | Definitions.hex_73.hex_b1.Def_OAICharVarSeams002
-- name    : OAICharVarSeams002
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T15:29:26.088276+00:00
-- url     : https://prove2.me/theorems/73b1553d-cf48-570e-aa1e-17eef4934dd4
-- title:
--   Definitions for OpenAI's character-variety seam challenge (family 027), part 002: Cutting.MarkedDiagram, Frames.Mirror
-- statement:
--   Part of the definitions that the statement `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams` reaches, with the lemmas and instances those definitions need, cut by the prove2.me carver from a port of OpenAI's modules under `lean/OAI/AlgebraicGeometry/CharacterVarieties/` (openai/math, result family 027, commit 3344da5). The code is OpenAI's, unchanged except that four uses of the newer core lemma names `ite_eq_left`, `ite_eq_right`, `dite_eq_left`, `dite_eq_right` are written `if_pos`, `if_neg`, `dif_pos`, `dif_neg`, and two `simp` calls in `twoFlagGrid_spans` are given `iSup_of_empty` (where these occur in this bundle).
--
--   OpenAI modules drawn from: Cutting.MarkedDiagram, Frames.Mirror.
--
--   Definitions and structures declared (3): `cutOldSideValues`, `cutShortSideValues`, `refinedCutSideValues`.
--
--   It also holds 1 lemma(s) and 0 instance(s) that these or later definitions need.
--
--   Imports the bundles Def_OAICharVarSeams000; imported by Def_OAICharVarSeams007.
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
lemma refinedMarkedSide_apply (hproper : D.Proper)
    (hmax : ∀ f,D.rank f≤D.rank (D.ports.facet ⟨q,none⟩))
    (f : D.ports.RefinedBandFacet q d) (b : Fin (D.refinedMarkedCount q d f))
    (i : Fin (D.refinedMarkedLength q d f b)) :
    D.refinedMarkedSide q d hproper hmax ⟨f,b,i⟩=
      ((D.refinedPreDiagram q d).graftCircleEntry q (D.ports.refinedBandForSeam q d)
        (D.refinedMarkedLabel q d ⟨f,b⟩) i) := rfl
end IntegralCharacterVarieties.SurfacePresentation.Diagram

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Frames_Mirror
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable TwoFlagBand NamedBandGrades
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]
    (D : Diagram F S V arity) (q : S)
    {r : ℕ} (d : RankShape (arity q) (arity q) r)
    (hp : D.rank (D.ports.facet ⟨q,none⟩)=r)
    (hc : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.row i))
    (hc' : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.col i))
local notation "B" => D.ports.refinedBandForSeam q d
local notation "A" => D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q d)

/-- The selected original parent side changes from P to J; children retain their transports over the
coefficient ring. -/
def cutOldSideValues (old : D.SideValues (R:=R)) (J : (Matrix (Fin (D.rank (D.ports.facet ⟨q,none⟩))) (Fin (D.rank (D.ports.facet ⟨q,none⟩))) R)ˣ) : D.SideValues (R:=R)
  | ⟨s,none⟩ => if h : s=q then h.symm ▸ J else old ⟨s,none⟩
  | ⟨s,some i⟩ => old ⟨s,some i⟩

/-- New strip sides have identity transport except for the mirror principal short seam, which
carries Y = T⁻¹ J⁻¹ P T. -/
def cutShortSideValues (Y : (Matrix (Fin (D.rank (D.ports.facet ⟨q,none⟩))) (Fin (D.rank (D.ports.facet ⟨q,none⟩))) R)ˣ) (b : Bool) (i : Option (Fin (arity q))) :
    _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.FacetUnit (R:=R) D.rank (D.ports.facet ⟨q,i⟩) := by
  cases i with
  | none => exact if b then Y else 1
  | some _ => exact 1

variable [Finite V]
local notation "C" => D.refinedCutDiagram q d hp hc hc'

def refinedCutSideValues (old : D.SideValues (R:=R)) (J Y : (Matrix (Fin (D.rank (D.ports.facet ⟨q,none⟩))) (Fin (D.rank (D.ports.facet ⟨q,none⟩))) R)ˣ) : (C).SideValues (R:=R) :=
  graftSideValues (A) (B).doublePatch (doubleDecoration (B).decoration) q
    ((B).patch.double_signatureMatch (B).decoration (B).patch_signatureMatch (B).shortFirst (B).shortLast)
    (fun i => by rw [(B).double_signature_plus]; cases i <;> rfl)
    (fun i => by rw [(B).double_signature_minus]; cases i <;> rfl)
    (D.ports.refinedRank q d D.rank) (D.cutOldSideValues q old J) (D.cutShortSideValues q Y)

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end


