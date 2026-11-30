-- Prove2me | Definitions.hex_b5.hex_e7.Def_OAICharVarSeams007
-- name    : OAICharVarSeams007
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T15:34:09.584327+00:00
-- url     : https://prove2.me/theorems/b5e71eb3-2129-589f-81da-9dbe3c5eba1e
-- title:
--   Definitions for OpenAI's character-variety seam challenge (family 027), part 007: Cutting.MarkedDiagram, Frames.Mirror
-- statement:
--   Part of the definitions that the statement `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams` reaches, with the lemmas and instances those definitions need, cut by the prove2.me carver from a port of OpenAI's modules under `lean/OAI/AlgebraicGeometry/CharacterVarieties/` (openai/math, result family 027, commit 3344da5). The code is OpenAI's, unchanged except that four uses of the newer core lemma names `ite_eq_left`, `ite_eq_right`, `dite_eq_left`, `dite_eq_right` are written `if_pos`, `if_neg`, `dif_pos`, `dif_neg`, and two `simp` calls in `twoFlagGrid_spans` are given `iSup_of_empty` (where these occur in this bundle).
--
--   OpenAI modules drawn from: Cutting.MarkedDiagram, Frames.Mirror.
--
--   Definitions and structures declared (3): `namedCutOrigFrames`, `namedCutVertexFrames`, `namedCutPortFrames`.
--
--   It also holds 1 lemma(s) and 0 instance(s) that these or later definitions need.
--
--   Imports the bundles Def_OAICharVarSeams002, Def_OAICharVarSeams005, Def_OAICharVarSeams006; imported by Def_OAICharVarSeams008.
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
import Definitions.hex_73.hex_b1.Def_OAICharVarSeams002
import Definitions.hex_0a.hex_32.Def_OAICharVarSeams005
import Definitions.hex_0d.hex_ec.Def_OAICharVarSeams006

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
lemma refinedMarkedSide_color (hproper : D.Proper)
    (hmax : ∀ f,D.rank f≤D.rank (D.ports.facet ⟨q,none⟩))
    (f : D.ports.RefinedBandFacet q d) (b : Fin (D.refinedMarkedCount q d f))
    (i : Fin (D.refinedMarkedLength q d f b)) :
    (D.ports.refinedAtomicGraft q d).facet (D.refinedMarkedSide q d hproper hmax ⟨f,b,i⟩)=f := by
  rw [D.refinedMarkedSide_apply]
  exact (next_pow_color (D.refinedPreDiagram q d).ports q (D.ports.refinedBandForSeam q d)
    ((D.refinedPreDiagram q d).graftCircleBase q (D.ports.refinedBandForSeam q d)
      (D.refinedMarkedLabel q d ⟨f,b⟩)) i.val).trans (D.refinedMarkedBase_color q d f b)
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
open scoped Classical
open OccurrenceIncidence VertexTable TwoFlagBand NamedBandGrades
variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {f h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) f h)
local notation "C" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks

def namedCutOrigFrames (v : Fin (w.shape.atomicBand.length+1)) :=
  LocalRanks.transportFrames (D.namedCut_orig_localRanks q w v) (w.vertexFrames v)

def namedCutVertexFrames (old : D.PortFrames (R:=K))
    (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))))
    (v : V ⊕ (Fin (w.shape.atomicBand.length+1) ⊕ Fin (w.shape.atomicBand.length+1))) :
    (p : ((C).ports.kind v).table.Port) →
      MatrixIso K (((C).vertexRanks v).Columns p) (((C).vertexRanks v).Parent p) := by
  rcases v with v|v|v
  · exact D.refinedOldFrames q w.shape rfl w.rowRanks w.colRanks old v
  · exact D.namedCutOrigFrames q w v
  · exact D.namedCutMirrorFrames q w T v

def namedCutPortFrames (old : D.PortFrames (R:=K))
    (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)))) : (C).PortFrames (R:=K) :=
  fun p => D.namedCutVertexFrames q w old T p.1 p.2

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end


