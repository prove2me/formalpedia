-- Prove2me | solution 1 for Formalism.L2.Th1.E.TransW.Sim.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:50:21.102823+00:00
-- url     : https://prove2.me/submissions/781edf42-6087-455f-bfd2-7f8b1e51a807

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Definitions.hex_a6.hex_dc.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_TransW
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.F (opU sgStar th0 taylor0)
open Formalism.L2.Th1.B (fExp)
open Formalism.L2.Th1.E.TransW
variable {K : Type} [NormedField K]
namespace Formalism.L2.Th1.E.TransW
namespace Sim
theorem _root_.solution {f g f' g' : K⟦X⟧} (h1 : Sim f g) (h2 : Sim f' g') : Sim (f * f') (g * g') := by
  obtain ⟨ρ, hρ, rfl⟩ := h1
  obtain ⟨σ, hσ, rfl⟩ := h2
  exact ⟨ρ * σ, by rw [norm_mul, hρ, hσ, one_mul], by rw [map_mul]; ring⟩
end Sim
end Formalism.L2.Th1.E.TransW
