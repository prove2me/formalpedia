-- Prove2me | solution 1 for length_base_t0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:51:37.836338+00:00
-- url     : https://prove2.me/submissions/0e6d5ace-eb98-4793-9f99-ca4638c2d8fb

import Definitions.hex_8d.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_LenBaseHolds
import Definitions.hex_df.hex_c0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LengthBaseT0
import Theorems.hex_f5.hex_99.Thm_PoleLengthBounds_lenBase_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : ∀ {D : Formalism.BasicNotions.D7} {B : Formalism.MainNotions.WeightFamilies.Prov D} {P : Formalism.MainNotions.ModuliIntegralCharts.Prov D} {j : ℕ}
    {X : Formalism.MainNotions.WeightAlgebra.PJ D B P j} {ka wL wF : Formalism.MainNotions.WeightFamilies.Wt D j},
    Formalism.MainNotions.Gaps.EtaleWeightGaps.LenBase (X := X) (ka := ka) (wL := wL) (wF := wF) :=
  PoleLengthBounds.lenBase_holds
