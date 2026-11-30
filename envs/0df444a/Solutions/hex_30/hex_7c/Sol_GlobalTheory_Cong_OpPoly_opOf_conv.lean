-- Prove2me | solution 1 for GlobalTheory.Cong.OpPoly.opOf_conv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:10:46.51084+00:00
-- url     : https://prove2.me/submissions/44a0d029-7366-4ed9-88cf-e690941b41e1

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_9c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OpOfAevalExists
import Theorems.hex_87.hex_7b.Thm_GlobalTheory_Cong_OpPoly_opHom_apply
import Theorems.hex_8a.hex_82.Thm_GlobalTheory_Cong_OpPoly_opOf_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Cong
noncomputable section
open GlobalTheory GlobalTheory.Cong GlobalTheory.Cong.OpPoly
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
namespace GlobalTheory.Cong.OpPoly
theorem _root_.solution (F f : G →₀ ℂ) (v : V) : opOf ρ (conv F f) v = opOf ρ F (opOf ρ f v) := by
  rw [← opHom_apply]
  simp only [conv, Finsupp.sum, map_sum, opHom_apply, opOf_single]
  simp only [opOf, Finsupp.sum, map_sum, map_smul, Finset.smul_sum, mul_smul, map_mul, Module.End.mul_apply]
end GlobalTheory.Cong.OpPoly
