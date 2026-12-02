-- Prove2me | solution 1 for LateralTheory.E.SpreadPf.Spread_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T16:37:02.177843+00:00
-- url     : https://prove2.me/submissions/c519497b-6d58-4238-ba33-ab3d6fab5a5f

import Definitions.hex_44.hex_3f.Def_Development_EtaleCohomology_EtaleSheaves_DescendPf
import Definitions.hex_48.hex_70.Def_Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_EtSpreads

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.SpreadPf
namespace LateralTheory.E.SpreadPf
theorem _root_.solution (hE : EtSpreads) : LateralTheory.E.DescendPf.Spread := by
  intro A O f hf C _ _ _
  obtain ⟨J, _, _, D, t, s, hc, hJ⟩ := hf
  have hC : Et (CommRingCat.ofHom (algebraMap O C) : O ⟶ CommRingCat.of C) := by
    change (algebraMap O C).Etale
    exact RingHom.etale_algebraMap.mpr inferInstance
  obtain ⟨j, T', f', g', hP, hf'⟩ := hE.exists_isPushout hc _ hC
  exact ⟨D.obj j, t.app j, s.app j, T', f', g'.hom, (hJ j).1, hf', (hJ j).2, hP.flip⟩
end LateralTheory.E.SpreadPf
