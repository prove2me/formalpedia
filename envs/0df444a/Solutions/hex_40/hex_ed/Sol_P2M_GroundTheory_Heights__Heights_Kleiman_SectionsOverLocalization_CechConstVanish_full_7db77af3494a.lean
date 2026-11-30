-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_full_7db77af3494a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:37:37.161205+00:00
-- url     : https://prove2.me/submissions/55c3d959-2966-405d-a845-cbb9613d7841

import Mathlib
import Definitions.hex_2a.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ConstVanishHypSegment
import Definitions.hex_98.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechConstVanish
import Theorems.hex_eb.hex_69.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_constD_edge_cefe3d240335
import Theorems.hex_ee.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_oz_of_lt_d71e2301e72a
import Theorems.hex_83.hex_78.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_pathF_edge_68d00ddefdef
import Theorems.hex_48.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_exists_edge_f1f2cb772eb3
import Theorems.hex_36.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_vtx_pt_de30b28d575f
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell faceSign)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
  {V : Type} [AddCommGroup V]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
theorem _root_.solution : CechConstVanish.Statement := by
  intro K _ _ ι _ V _ G z hz
  by_cases hG : ∀ k, (G k).Nonempty
  swap
  · simp only [not_forall, Finset.not_nonempty_iff_eq_empty] at hG
    obtain ⟨k, hk⟩ := hG
    refine ⟨0, fun J hJ => ?_⟩
    exfalso
    obtain ⟨i, hi⟩ := J.2.1 k
    have := hJ k hi
    rw [hk] at this
    simp at this
  choose e he using hG
  refine ⟨fun c => pathF z e (vtx c), fun J hJ => ?_⟩
  obtain ⟨a, k, u, v, huv, haJ, hu, hv, rfl⟩ := exists_edge J
  have ha : ∀ l, a l ∈ G l := fun l => hJ l (haJ l)
  rw [constD_edge _ a k u v huv, vtx_pt, vtx_pt, pathF_edge z hz he ha (hJ k hu) (hJ k hv), oz_of_lt z huv]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
