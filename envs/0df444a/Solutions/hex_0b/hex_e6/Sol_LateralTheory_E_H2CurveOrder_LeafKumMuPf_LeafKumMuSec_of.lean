-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.LeafKumMuPf.LeafKumMuSec_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:57:03.100523+00:00
-- url     : https://prove2.me/submissions/4c1f9d70-6477-4735-8a1a-c21c1cb239ad

import Definitions.hex_16.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSeqPf
import Definitions.hex_e0.hex_3f.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuPf
import Theorems.hex_be.hex_f5.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuPf_kerSec_inj
import Theorems.hex_9f.hex_ca.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuPf_secMap_comp
import Theorems.hex_81.hex_86.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuPf_secMap_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuPf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.H2CurveOrder.LeafKumMuPf
theorem _root_.solution (hU : LeafKumMuUnits) : LeafKumMuSec := by
  intro q _ B _ hq
  obtain ⟨κ, h0, hκ⟩ := hU q B hq
  refine ⟨kernel.lift _ κ h0, fun U hUB => ?_⟩
  obtain ⟨hi, hs⟩ := hκ U hUB
  have hc : ∀ t : Sec ((restr (Int.castRingHom (ZMod q))).obj (tw q 1)) U, Sec.map (kernel.ι _) (Sec.map (kernel.lift _ κ h0) t) = Sec.map κ t := by
    intro t; rw [← secMap_comp, kernel.lift_ι]
  refine ⟨fun a b hab => hi ?_, fun y => ?_⟩
  · rw [← hc, ← hc, hab]
  · obtain ⟨t, ht⟩ := hs (Sec.map (kernel.ι _) y) (by rw [← secMap_comp, kernel.condition, secMap_zero])
    exact ⟨t, kerSec_inj _ U (by rw [hc, ht])⟩
end LateralTheory.E.H2CurveOrder.LeafKumMuPf
