-- Prove2me | solution 1 for PI.TermsAtPtFiniteW.star_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:37:02.271843+00:00
-- url     : https://prove2.me/submissions/8966b497-f47a-4bcb-84ba-291c38cd41a2

import Mathlib
import Definitions.hex_e5.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CarrierRow
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Definitions.hex_9a.hex_a9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TermAttrConst
import Definitions.hex_8e.hex_42.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TermCarrierStable
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_0c.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_ZhatRed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermsAtPtFiniteW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.TermsAtPtFiniteW
theorem _root_.solution (D : D7) (o : 𝓞 D.host.E) : ∃ o' : 𝓞 D.host.E, (o' : D.host.E) = star (o : D.host.E) := by
  refine ⟨⟨star (o : D.host.E), ?_⟩, rfl⟩
  have h : IsIntegral ℤ (o : D.host.E) := o.2
  exact (h.map (starRingEnd D.host.E).toIntAlgHom)
end PI.TermsAtPtFiniteW
