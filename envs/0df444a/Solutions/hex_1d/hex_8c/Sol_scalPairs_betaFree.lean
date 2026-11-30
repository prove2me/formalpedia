-- Prove2me | solution 1 for scalPairs_betaFree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:21:15.643137+00:00
-- url     : https://prove2.me/submissions/6cb06f7e-9d69-4503-939a-5d327acd1a54

import Definitions.hex_79.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaIndependence_YliftLeOrth
import Definitions.hex_e7.hex_6d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BetaModX
import Definitions.hex_28.hex_75.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_BetaIndep
import Theorems.hex_7c.hex_a2.Thm_PI_UnitaryGroupMassFormula_BetaIndep_betaIndep_of
import Theorems.hex_e4.hex_58.Thm_beta_mod_iota_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem _root_.solution (D : Formalism.BasicNotions.D7) (u u' : D.what₂.Word) : PI.ScalPairs.BetaFree D u u' :=
  PI.UnitaryGroupMassFormula.BetaIndep.betaIndep_of D u u' (beta_mod_iota_surjective D u u')
