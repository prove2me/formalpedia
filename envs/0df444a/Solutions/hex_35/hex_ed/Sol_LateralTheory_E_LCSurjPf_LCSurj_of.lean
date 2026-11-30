-- Prove2me | solution 1 for LateralTheory.E.LCSurjPf.LCSurj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:32:53.664145+00:00
-- url     : https://prove2.me/submissions/1796603d-b1ae-4c15-a8e9-4b01c303a9b7

import Definitions.hex_88.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_LCBijPf
import Definitions.hex_46.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LSecGluePf
import Definitions.hex_1c.hex_97.Def_Development_EtaleCohomology_EtaleSheaves_LCSurjPf
import Theorems.hex_42.hex_e9.Thm_LateralTheory_E_LCSurjPf_sec_sep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.LCSurjPf
namespace LateralTheory.E.LCSurjPf
theorem _root_.solution (hL : LocForm) (hD : Descent) : LateralTheory.E.LCBijPf.LCSurj := by
  intro q _ i m hm B _ ζ y
  obtain ⟨ψ, hψ⟩ := hD q i m hm B ζ y (hL q i B ζ y)
  exact ⟨ψ, (sec_sep _ _ _ _ hψ).symm⟩
end LateralTheory.E.LCSurjPf
