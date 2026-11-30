-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.leafIndExc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:50:05.649446+00:00
-- url     : https://prove2.me/submissions/702e6b40-a483-4efd-8e6c-daeb78f3e395

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_0b.hex_2d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExcPf
import Theorems.hex_c9.hex_c9.Thm_LateralTheory_CohomologicalPurity_off_map
import Theorems.hex_7b.hex_0f.Thm_P2M_LateralTheory_CohomologicalPurity_Hs_pull_comp__4aecb81de1d7
import Theorems.hex_8b.hex_81.Thm_LateralTheory_CohomologicalPurity_opnMap_comp
import Theorems.hex_76.hex_62.Thm_LateralTheory_CohomologicalPurity_opnMap_congr
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution (hN : LeafNbhdExc) (hC : LeafHsCont) : LeafIndExc := by
  intro a1 a4 b1 q A B _ _ φ I hI hInd hq h n i
  obtain ⟨J, _, _, D, s, t, ⟨hcol⟩, hst⟩ := hInd
  have hs : ∀ j, Nbhd (A := A) (s.app j).hom I := fun j => (hst j).1
  have he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ := fun j => (hst j).2
  obtain ⟨hsurj, hinj⟩ := hC a1 a4 b1 q φ I hI hq J D s t hcol he n i
  have hsle : ∀ j, off (D.obj j) (I.map (s.app j).hom) ≤ Spec.map (s.app j) ⁻¹ᵁ off A I := fun j =>
    le_of_eq (off_map (s.app j).hom I)
  have hE : ∀ j, Function.Bijective (Hs.pull q (opnMap (Spec.map (s.app j)) _ _ (hsle j)) n i) := fun j =>
    hN a1 q (s.app j).hom I (hs j) hq (hsle j) n i
  have hB : ∀ j, off B (I.map φ) ≤ Spec.map (t.app j) ⁻¹ᵁ off (D.obj j) (I.map (s.app j).hom) := fun j => by
    intro x hx
    have hx' := h hx
    rw [← he j, Spec.map_comp] at hx'
    have e := off_map (s.app j).hom I
    simp only [CommRingCat.ofHom_hom] at e
    rw [e]
    exact hx'
  have hfac : ∀ j (h1 : off B (I.map φ) ≤ Spec.map (t.app j) ⁻¹ᵁ off (D.obj j) (I.map (s.app j).hom)),
      opnMap (Spec.map (CommRingCat.ofHom φ)) (off B (I.map φ)) (off A I) h =
        opnMap (Spec.map (t.app j)) _ _ h1 ≫ opnMap (Spec.map (s.app j)) _ _ (hsle j) := by
    intro j h1
    have hcomp : off B (I.map φ) ≤ (Spec.map (t.app j) ≫ Spec.map (s.app j)) ⁻¹ᵁ off A I := by
      rw [← Spec.map_comp, he j]; exact h
    exact (opnMap_congr (by rw [← Spec.map_comp, he j]) _ _ _ hcomp).trans
      (opnMap_comp _ _ _ _ _ h1 (hsle j) hcomp)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨j⟩ := IsFiltered.nonempty (C := J)
    rw [hfac j (hB j), Hs.pull_comp'] at hz
    obtain ⟨k, f, h', hk⟩ := hinj j (hB j) _ hz
    have hn : s.app k = s.app j ≫ D.map f := by
      have := s.naturality f
      simpa using this
    have hk' : opnMap (Spec.map (s.app k)) _ _ (hsle k) =
        opnMap (Spec.map (D.map f)) _ _ h' ≫ opnMap (Spec.map (s.app j)) _ _ (hsle j) := by
      have hcomp : off (D.obj k) (I.map (s.app k).hom) ≤ (Spec.map (D.map f) ≫ Spec.map (s.app j)) ⁻¹ᵁ off A I := by
        rw [← Spec.map_comp, ← hn]; exact hsle k
      exact (opnMap_congr (by rw [← Spec.map_comp, ← hn]) _ _ _ hcomp).trans
        (opnMap_comp _ _ _ _ _ h' (hsle j) hcomp)
    apply (injective_iff_map_eq_zero _).1 (hE k).1
    rw [hk', Hs.pull_comp', hk]
  · intro x
    obtain ⟨j, h1, y, hy⟩ := hsurj x
    obtain ⟨z, hz⟩ := (hE j).2 y
    exact ⟨z, by rw [hfac j h1, Hs.pull_comp', hz, hy]⟩
end LateralTheory.CohomologicalPurity
