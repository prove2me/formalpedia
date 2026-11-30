-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcSp.leafDblCok_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:35:46.852129+00:00
-- url     : https://prove2.me/submissions/3d8592ee-4a29-41db-adb7-a2ea5f5a5b2c

import Definitions.hex_1c.hex_9f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsRelPfSplit
import Definitions.hex_16.hex_86.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDblCokPf
import Theorems.hex_c4.hex_1d.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_chains_isPushout
import Theorems.hex_b4.hex_fc.Thm_LateralTheory_CohomologicalPurity_Thom_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcSp
namespace LateralTheory.CohomologicalPurity.Thom.ExcSp
theorem _root_.solution : LeafDblCok := by
  intro R _ P _ n
  by_cases hn : ∃ p : ℕ, -(p : ℤ) = n
  · obtain ⟨p, rfl⟩ := hn
    exact isIso_cokernel_map_of_isPushout (chains_isPushout R P p)
  · push Not at hn
    have hz : ∀ E : Spc, IsZero (((chains R).obj E).X n) := fun E =>
      HomologicalComplex.isZero_extend_X _ _ _ (fun i => hn i)
    have hc : ∀ {E E' : Spc} (f : E ⟶ E'), IsZero (cokernel (((chains R).map f).f n)) := fun f => by
      rw [IsZero.iff_id_eq_zero]
      exact coequalizer.hom_ext ((hz _).eq_of_src _ _)
    exact ⟨⟨0, (hc _).eq_of_src _ _, (hc _).eq_of_src _ _⟩⟩
end LateralTheory.CohomologicalPurity.Thom.ExcSp
