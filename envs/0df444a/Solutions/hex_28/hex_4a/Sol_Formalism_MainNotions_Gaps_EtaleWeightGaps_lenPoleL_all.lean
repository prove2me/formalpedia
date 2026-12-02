-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.lenPoleL_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:35:47.302332+00:00
-- url     : https://prove2.me/submissions/b70556fa-51ce-463e-a4d6-2a8a05949e01

import Definitions.hex_df.hex_c0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LengthBaseT0
import Definitions.hex_bd.hex_88.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LengthPoleInLift
import Definitions.hex_a8.hex_60.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroBundledOfLengths
import Definitions.hex_e2.hex_a1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroBundledOfLift
import Theorems.hex_0f.hex_e0.Thm_length_pole_t0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {D : D7} {B : Formalism.MainNotions.WeightFamilies.Prov D} {P : Formalism.MainNotions.ModuliIntegralCharts.Prov D} :
    ∀ (j : ℕ) (X : PJ D B P j) (ka wL wF : Formalism.MainNotions.WeightFamilies.Wt D j), LenPoleL (X := X) (ka := ka) (wL := wL) (wF := wF) := by
  intro j X ka wL wF G la Q S CRm T e c hOk hLift hW
  exact length_pole_t0 G la Q S CRm T e c hOk hW hLift
end Formalism.MainNotions.Gaps.EtaleWeightGaps
