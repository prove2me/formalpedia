-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.exists_isStrictPullback_of_isomorphic_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:42:52.0858+00:00
-- url     : https://prove2.me/submissions/d6cd8937-e74e-4048-9256-dd9cac981895

import Mathlib
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_e6.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupSequenceFlatBaseChange
import Definitions.hex_43.hex_f4.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupFlatDescent
import Definitions.hex_a3.hex_5e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_PullbackBlowupSequenceComposition
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_8b.hex_00.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_SequenceIsomorphism
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_17.hex_58.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupSequenceDescentDatum
import Theorems.hex_90.hex_85.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_blowupMorphism
import Theorems.hex_1a.hex_30.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_center
import Theorems.hex_85.hex_e7.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_isoObjZero_hom
import Theorems.hex_7d.hex_44.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_length
import Theorems.hex_f0.hex_87.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_blowupMorphism_eq_transitionMap
import Theorems.hex_e2.hex_89.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_iso_hom_comp_projectionToBase
import Theorems.hex_c8.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_projectionToBase_zero
import Theorems.hex_8e.hex_e8.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_transitionMap_def
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_blowupMorphism
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_isoObjZero_hom
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_length


section
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
private theorem baseChange_projectionToBase_eq_fst {X X' : Scheme.{u}} (s : SequenceOfBlowups X)
    (φ : X' ⟶ X) [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.baseChange φ).projectionToBase i = pullback.fst φ (s.projectionToBase i) := by
  induction i with
  | zero =>
    rw [SequenceOfBlowups.projectionToBase_zero, SequenceOfBlowups.baseChange_isoObjZero_hom]
  | succ n ih =>
    have hb : (s.baseChange φ).transitionMapSucc n ≫ (s.baseChange φ).projectionToBase n
        = (s.baseChange φ).projectionToBase (n + 1) := by
      rw [SequenceOfBlowups.blowupMorphism_eq_transitionMap]
      exact SequenceOfBlowups.transitionMap_comp_projectionToBase _ _
    rw [← hb, ih, SequenceOfBlowups.baseChange_blowupMorphism]
    exact SequenceOfBlowups.pullbackTransitionMap_comp_fst s φ _
private theorem exists_isStrictPullbackSequenceOfBlowups_of_descentDatum {W Y : Scheme.{u}} (g : W ⟶ Y)
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.QuasiCompact g] (t : SequenceOfBlowups W)
    (D : SequenceOfBlowupsDescentDatum g t) : ∃ s : SequenceOfBlowups Y, IsStrictPullbackBlowupSeq g t s := by
  refine ⟨descendedSequenceOfBlowups g t D, rfl, fun i _ => (descendedSchemeDataAt g t D i).gam, ?_, ?_, ?_⟩
  · show (descendedSchemeDataAt g t D 0).gam ≫ (descendedSequenceOfBlowups g t D).isoZero.hom = t.isoZero.hom ≫ g
    have h0 : (descendedSchemeDataAt g t D 0).gam = t.projectionToBase 0 ≫ g := rfl
    rw [h0, SequenceOfBlowups.projectionToBase_zero]
    exact Category.comp_id _
  · intro i hi
    have hmap : (descendedSequenceOfBlowups g t D).transitionMapSucc i = descendedBlowupMorphism g t D i := by
      rw [SequenceOfBlowups.blowupMorphism_eq_transitionMap, SequenceOfBlowups.transitionMap_def]
      exact Functor.ofOpSequence_map_homOfLE_succ (descendedBlowupMorphism g t D) i
    rw [hmap]
    exact (descendedBlowupAt g t D i (descendedSchemeDataAt g t D i)).hpb hi
  · intro i hi
    exact (descendedBlowupAt g t D i (descendedSchemeDataAt g t D i)).hcen hi
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution {W Y : Scheme.{u}}
    (g : W ⟶ Y) [AlgebraicGeometry.Flat g] [AlgebraicGeometry.QuasiCompact g] (t : SequenceOfBlowups W)
    (h : (t.baseChange (pullback.fst g g)).Isomorphic (t.baseChange (pullback.snd g g))) :
    ∃ s : SequenceOfBlowups Y, IsStrictPullbackBlowupSeq g t s := by
  obtain ⟨-, e, hzero, hstep, hcen⟩ := h
  have hlp : (t.baseChange (pullback.fst g g)).length = t.length :=
    t.baseChange_length (pullback.fst g g)
  refine exists_isStrictPullbackSequenceOfBlowups_of_descentDatum g t
    { iso := fun i hi => e i (by rw [hlp]; exact hi)
      comp_fst := ?_
      center_comap := ?_
      comp_step := ?_ }
  · intro i hi
    have key := SequenceOfBlowups.iso_hom_comp_projectionToBase (t.baseChange (pullback.fst g g))
      (t.baseChange (pullback.snd g g)) _ e hstep hzero i (by rw [hlp]; exact hi)
    rw [baseChange_projectionToBase_eq_fst, baseChange_projectionToBase_eq_fst] at key
    exact key
  · intro i hi
    have key := hcen i (by rw [hlp]; exact hi)
    rw [SequenceOfBlowups.baseChange_center, SequenceOfBlowups.baseChange_center] at key
    exact key
  · intro i hi
    have key := hstep i (by rw [hlp]; exact hi)
    rw [SequenceOfBlowups.baseChange_blowupMorphism, SequenceOfBlowups.baseChange_blowupMorphism] at key
    exact key
end FunctorialResolution.EmbeddedResolution
