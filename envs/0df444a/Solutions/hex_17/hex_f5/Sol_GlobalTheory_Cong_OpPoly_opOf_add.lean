-- Prove2me | solution 1 for GlobalTheory.Cong.OpPoly.opOf_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:56:44.295428+00:00
-- url     : https://prove2.me/submissions/5e0ac52d-f8ed-49f7-9ea8-38191498ab89

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_9c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OpOfAevalExists
import Theorems.hex_87.hex_7b.Thm_GlobalTheory_Cong_OpPoly_opHom_apply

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
theorem _root_.solution (F F' : G →₀ ℂ) (v : V) : opOf ρ (F + F') v = opOf ρ F v + opOf ρ F' v := by
  simp only [← opHom_apply, map_add]
end GlobalTheory.Cong.OpPoly
