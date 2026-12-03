-- Prove2me | solution 1 for Formalism.MainNotions.N.K.QS.coverClause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:45:18.526192+00:00
-- url     : https://prove2.me/submissions/4877cb5b-dcc6-43c4-83ce-57a768503c25

import Definitions.hex_a6.hex_e2.Def_Formalism_AdmissibleDesigns_InertiaActsTrivially
import Definitions.hex_cc.hex_01.Def_Formalism_AdmissibleDesigns_CharacterTrivialWhereLattice
import Theorems.hex_c6.hex_61.Thm_Formalism_MainNotions_N_K_QS_first_character_unramified
import Theorems.hex_2e.hex_f1.Thm_Formalism_MainNotions_N_K_QS_ine_le_I

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Finset Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.QS
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.SplitClassesAll Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.FIN
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
namespace Formalism.MainNotions.N.K.QS
theorem _root_.solution : CoverClause i dc Dd := by
  intro v
  by_cases hl : v ∈ placesOver D.host.E (D.nd.l i)
  · right; right
    have hrc := (dc.cover v).2 hl
    have hv : v ∈ plSet i dc := by
      unfold plSet
      rcases hrc with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    refine ⟨idx i dc v, ?_, I i dc (idx i dc v), first_character_unramified i dc Dd _, ine_le_I i dc hv⟩
    rcases hrc with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨v, h⟩, Finset.mem_univ _, rfl⟩)
  by_cases hS : v ∈ D.nd.S i
  · exact Or.inr (Or.inl ⟨⟨v, hS⟩, le_rfl⟩)
  by_cases hQ : v ∈ D.nd.Q i
  · right; right
    have hv : v ∈ plSet i dc := Finset.mem_union_right _ hQ
    exact ⟨idx i dc v, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQ)),
      I i dc (idx i dc v), first_character_unramified i dc Dd _, ine_le_I i dc hv⟩
  · exact Or.inl ⟨⟨v, hl, hS, hQ⟩, le_rfl⟩
end Formalism.MainNotions.N.K.QS
