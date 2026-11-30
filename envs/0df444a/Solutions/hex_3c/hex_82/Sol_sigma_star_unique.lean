-- Prove2me | solution 1 for sigma_star_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:41:16.903536+00:00
-- url     : https://prove2.me/submissions/ca55f192-6bc1-4730-a522-0a9de2ac6638

import Mathlib
import Definitions.hex_91.hex_b7.Def_Formalism_PeriodIntegrals_SigmaStarUniq
import Definitions.hex_3f.hex_4b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AreaLat
import Definitions.hex_ec.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesUniqueness_SigmaStarUniqOf
import Definitions.hex_4a.hex_4f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SigmaStarUniq
import Theorems.hex_e2.hex_71.Thm_PI_SSU_sigmaStarUniq_of
import Theorems.hex_f0.hex_31.Thm_area_lattice_formula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.SigmaStarUniq := PI.SSU.sigmaStarUniq_of area_lattice_formula
