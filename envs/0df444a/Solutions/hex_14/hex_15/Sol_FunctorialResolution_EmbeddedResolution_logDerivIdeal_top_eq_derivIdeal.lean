-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.logDerivIdeal_top_eq_derivIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T11:50:07.260199+00:00
-- url     : https://prove2.me/submissions/07604862-0c23-4092-8944-53221a6037b6

import Mathlib
import Definitions.hex_f1.hex_3c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdeal
import Definitions.hex_05.hex_42.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_LogDerivativeIdeal
import Theorems.hex_7d.hex_bd.Thm_FunctorialResolution_EmbeddedResolution_mem_tangentDerivations
import Theorems.hex_62.hex_2d.Thm_FunctorialResolution_EmbeddedResolution_le_logDerivIdeal
import Theorems.hex_b2.hex_88.Thm_FunctorialResolution_EmbeddedResolution_derivation_apply_mem_logDerivIdeal
import Theorems.hex_f9.hex_e9.Thm_FunctorialResolution_EmbeddedResolution_logDerivIdeal_le_derivIdeal
import Theorems.hex_87.hex_84.Thm_FunctorialResolution_EmbeddedResolution_derivIdeal_le_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (J : Ideal S) :
    logDerivIdeal k (⊤ : Ideal S) J = derivIdeal k J := by
  refine le_antisymm (logDerivIdeal_le_derivIdeal k ⊤ J) ?_
  rw [derivIdeal_le_iff]
  refine ⟨le_logDerivIdeal k ⊤ J, fun D x hx => ?_⟩
  refine derivation_apply_mem_logDerivIdeal k ⊤ J D ?_ hx
  rw [mem_tangentDerivations]
  intro y _
  exact Submodule.mem_top
end FunctorialResolution.EmbeddedResolution
