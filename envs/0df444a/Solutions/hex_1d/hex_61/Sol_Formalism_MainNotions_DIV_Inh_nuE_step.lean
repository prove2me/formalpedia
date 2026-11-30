-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.nuE_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:27:52.449421+00:00
-- url     : https://prove2.me/submissions/0ab036e3-ab87-4dab-a6b6-ebbc4eb025b8

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau)
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (a : ℕ) (h : a + 1 < D.R.m) : (D.R.t : ℚ) + 3 ≤ nuE D τ (a + 1) - nuE D τ a := by
  have ha : a < D.R.m := by omega
  have h1 : ((D.R.t : ℚ) + 3) / 2 ≤ (D.hc τ).e ⟨a + 1, h⟩ - (D.hc τ).b ⟨a + 1, h⟩ := (D.hc τ).gap_be ⟨a + 1, h⟩
  have h2 : ((D.R.t : ℚ) + 3) / 2 ≤ (D.hc τ).b ⟨a + 1, h⟩ - (D.hc τ).e ⟨a, ha⟩ := (D.hc τ).gap_eb ⟨a, ha⟩ h
  unfold nuE
  rw [dif_pos h, dif_pos ha]
  linarith
end Formalism.MainNotions.DIV.Inh
