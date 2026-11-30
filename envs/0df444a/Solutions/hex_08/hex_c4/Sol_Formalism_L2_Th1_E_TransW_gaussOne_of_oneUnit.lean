-- Prove2me | solution 1 for Formalism.L2.Th1.E.TransW.gaussOne_of_oneUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:14:19.58721+00:00
-- url     : https://prove2.me/submissions/07c19b84-063a-4cbc-8825-facb379791f3

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Definitions.hex_a6.hex_dc.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_TransW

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
theorem _root_.solution {f : K⟦X⟧} (h : OneUnit f) : GaussOne f := by
  unfold OneUnit at h
  unfold GaussOne
  refine ⟨h.2, 0, ?_⟩
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h.1, norm_one]
end Formalism.L2.Th1.E.TransW
