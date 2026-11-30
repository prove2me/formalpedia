-- Prove2me | Definitions.hex_0a.hex_32.Def_OAICharVarSeams005
-- name    : OAICharVarSeams005
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T15:31:32.302281+00:00
-- url     : https://prove2.me/theorems/0a322f38-ecd5-5e0f-bba9-2c48fd16c423
-- title:
--   Definitions for OpenAI's character-variety seam challenge (family 027), part 005: Cutting.MarkedDiagram, Frames.CutFrames, Frames.Mirror
-- statement:
--   Part of the definitions that the statement `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams` reaches, with the lemmas and instances those definitions need, cut by the prove2.me carver from a port of OpenAI's modules under `lean/OAI/AlgebraicGeometry/CharacterVarieties/` (openai/math, result family 027, commit 3344da5). The code is OpenAI's, unchanged except that four uses of the newer core lemma names `ite_eq_left`, `ite_eq_right`, `dite_eq_left`, `dite_eq_right` are written `if_pos`, `if_neg`, `dif_pos`, `dif_neg`, and two `simp` calls in `twoFlagGrid_spans` are given `iSup_of_empty` (where these occur in this bundle).
--
--   OpenAI modules drawn from: Cutting.MarkedDiagram, Frames.CutFrames, Frames.Mirror.
--
--   Definitions and structures declared (1): `namedCutMirrorFrames`.
--
--   It also holds 5 lemma(s) and 0 instance(s) that these or later definitions need.
--
--   Imports the bundles Def_OAICharVarSeams001, Def_OAICharVarSeams003; imported by Def_OAICharVarSeams007.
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
import Definitions.hex_ed.hex_7a.Def_OAICharVarSeams001
import Definitions.hex_17.hex_f8.Def_OAICharVarSeams003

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
lemma refinedMarkedBase_color (f : D.ports.RefinedBandFacet q d)
    (b : Fin (D.refinedMarkedCount q d f)) :
    (D.ports.refinedAtomicGraft q d).facet
      ((D.refinedPreDiagram q d).graftCircleBase q (D.ports.refinedBandForSeam q d)
        (D.refinedMarkedLabel q d ⟨f,b⟩))=f := by
  unfold refinedMarkedLabel
  erw [Equiv.trans_apply,D.refinedCircleBase_color]
  exact CutCircleIndex.enumeration_facet D.boundaryCount (D.ports.facet ⟨q,none⟩) f b
end IntegralCharacterVarieties.SurfacePresentation.Diagram

end OAI
end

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
lemma refinedCut_orig_ranks (v : Fin (d.atomicBand.length+1)) (p) (c) :
    (d.vertexAtoms v).rank ⟨p,c⟩=((C).vertexRanks (.inr (.inl v))).rank p c := by
  exact ((d.vertexAtoms_rank v ⟨p,c⟩).trans
    (D.ports.refinedBandForSeam_rank q d D.rank hp hc hc' v ⟨p,c⟩).symm).trans
      (D.refinedCut_vertex_rank q d hp hc hc' (.inr (.inl v)) p c).symm
lemma refinedCut_mirror_ranks (v : Fin (d.atomicBand.length+1)) (p) (c) :
    (d.vertexAtoms v).mirror.rank ⟨p,c⟩=((C).vertexRanks (.inr (.inr v))).rank p c := by
  let z := (d.atomicBand.kind v).mirrorEnd.symm ⟨p,c⟩
  exact ((d.vertexAtoms_rank v z).trans
    (D.ports.refinedBandForSeam_rank q d D.rank hp hc hc' v z).symm).trans
      (D.refinedCut_vertex_rank q d hp hc hc' (.inr (.inr v)) p c).symm

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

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
lemma namedCut_orig_localRanks (v : Fin (w.shape.atomicBand.length+1)) :
    (w.shape.vertexAtoms v).localRanks=(C).vertexRanks (.inr (.inl v)) := by
  apply LocalRanks.ext_rank
  funext p c
  exact D.refinedCut_orig_ranks q w.shape rfl w.rowRanks w.colRanks v p c
lemma namedCut_mirror_localRanks (v : Fin (w.shape.atomicBand.length+1)) :
    (w.shape.vertexAtoms v).mirror.localRanks=(C).vertexRanks (.inr (.inr v)) := by
  apply LocalRanks.ext_rank
  funext p c
  exact D.refinedCut_mirror_ranks q w.shape rfl w.rowRanks w.colRanks v p c

def namedCutMirrorFrames (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
    (Fin (D.rank (D.ports.facet ⟨q,none⟩)))) (v : Fin (w.shape.atomicBand.length+1)) :=
  LocalRanks.transportFrames (D.namedCut_mirror_localRanks q w v) (w.mirrorVertexFrames T v)

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end


